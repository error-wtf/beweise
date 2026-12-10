"""forschung/abdeckung/CLAIM_SCHEMA.json: Die Wertebereiche des Schemas sind dieselben wie im Werkzeug, und die echten
Dateien des Abdeckungsaudits sowie die erzeugten Coverage-Zeilen halten das Schema ein. Die Prüfung mit `jsonschema`
ist keine Pflichtabhängigkeit des Release-Tors; fehlt die Bibliothek, werden die echten Dateien übersprungen und nur
der Abgleich der Wertebereiche geprüft."""
import importlib.util
import json
import unittest
from pathlib import Path

try:
    import jsonschema
except ImportError:
    jsonschema = None

ROOT = Path(__file__).resolve().parent.parent
ABD = ROOT / 'forschung/abdeckung'
spec = importlib.util.spec_from_file_location('check_coverage', ROOT / 'tools/check_coverage.py')
cc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cc)


class ClaimSchemaTests(unittest.TestCase):
    def setUp(self):
        self.schema = json.loads((ABD / 'CLAIM_SCHEMA.json').read_text(encoding='utf-8'))
        self.defs = self.schema['$defs']

    def teil(self, name):
        """Das Teilformular mit seinen Definitionen als eigenes Schema (die Verweise sind innerhalb dieses Dokuments auflösbar)."""
        return {'$defs': self.defs, '$ref': f'#/$defs/{name}'}

    def test_wertebereiche_wie_im_werkzeug(self):
        """Ändert das Werkzeug einen Wertebereich, muss das Schema mitziehen (und umgekehrt)."""
        for name, menge in (('art', cc.ARTEN), ('statusMathematik', cc.MATHEMATIK), ('abdeckung', cc.ABDECKUNG),
                            ('beziehung', cc.BEZIEHUNG), ('statusPhysik', cc.PHYSIK), ('entscheidung', cc.ENTSCHEIDUNG)):
            with self.subTest(name):
                self.assertEqual(set(self.defs[name]['enum']), menge)
        self.assertEqual(len(self.defs['coverageZeile']['required']), 25)
        self.assertEqual(self.defs['auditdatei']['properties']['claims']['items'], {'$ref': '#/$defs/claim'})

    def test_schema_ist_gueltig(self):
        if jsonschema is None:
            self.skipTest('jsonschema nicht installiert; Schema nur als JSON gelesen')
        jsonschema.Draft202012Validator.check_schema(self.schema)

    def test_echte_dateien_und_berichte(self):
        if jsonschema is None:
            self.skipTest('jsonschema nicht installiert')
        einheiten = cc.load(ABD / 'EINHEITEN.json')
        index, quittung = cc.lean_index()
        definitionen = cc.definitions_index(quittung)
        geprueft = {}
        for f in sorted((ABD / 'claims').glob('*.json')):
            with self.subTest(datei=f.name):
                d = json.loads(f.read_text(encoding='utf-8'))
                self.assertEqual(list(jsonschema.Draft202012Validator(self.teil('auditdatei')).iter_errors(d)), [])
                geprueft[f.stem] = cc.pruefe_einheit(f.stem, einheiten, index, definitionen)
        for f in sorted((ABD / 'gegenpruefung').glob('*.json')):
            with self.subTest(datei=f.name):
                d = json.loads(f.read_text(encoding='utf-8'))
                self.assertEqual(list(jsonschema.Draft202012Validator(self.teil('gegenpruefungsdatei')).iter_errors(d)), [])
        if geprueft:
            zeilen = json.loads(cc.berichte(geprueft, quittung, einheiten)['MANUSCRIPT_PROOF_COVERAGE.json'])['aussagen']
            pruef = jsonschema.Draft202012Validator(self.teil('coverageZeile'))
            for z in zeilen:
                self.assertEqual(list(pruef.iter_errors(z)), [], z['claim_id'])

    def test_widerspruch_vom_schema_erkannt(self):
        """Gegenprobe: Ein offener Status mit fehlender Lückenangabe oder ein unbekannter Status darf das Schema nicht passieren."""
        if jsonschema is None:
            self.skipTest('jsonschema nicht installiert')
        pruef = jsonschema.Draft202012Validator(self.teil('claim'))
        behauptung = {'id': 'D000-C001', 'art': 'THEOREM', 'fundstelle': {'zeile_von': 1, 'zeile_bis': 1},
                      'zitat': 'x' * 25, 'aussage': 'Aussage', 'status_mathematik': 'PROVEN_ANALYTIC',
                      'beleg_mathematik': 'Beweis', 'abdeckung': 'NOT_FORMALIZED', 'lean': [], 'luecke': 'es fehlt alles',
                      'status_physik': 'NOT_APPLICABLE'}
        self.assertEqual(list(pruef.iter_errors(behauptung)), [])
        ohne = {k: v for k, v in dict(behauptung, abdeckung='PARTIALLY_FORMALIZED').items() if k != 'luecke'}
        self.assertTrue(list(pruef.iter_errors(ohne)))
        falsch = dict(behauptung, status_mathematik='BEWIESEN')
        self.assertTrue(list(pruef.iter_errors(falsch)))
        kurz = dict(behauptung, zitat='zu kurz')
        self.assertTrue(list(pruef.iter_errors(kurz)))


if __name__ == '__main__':
    unittest.main()
