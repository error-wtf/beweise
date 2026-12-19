"""Gegenproben für den Aussagen-Abgleich (tools/compare_statements.py): Beweisänderungen sind erlaubt, Änderungen an
Aussage, Definition oder Deklarationsmenge nur mit passendem Korrektureintrag; eine veränderte Vorlage wird erkannt."""
import importlib.util
import json
import shutil
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location('compare_statements', ROOT / 'tools/compare_statements.py')
assert spec is not None and spec.loader is not None
cs = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cs)


def zeile(**werte):
    basis = {'repo': 'x/Modul.lean', 'korrekturarten': [], 'bytegleich': False, 'entfernt': [], 'hinzugefuegt': [], 'abweichungen': []}
    basis.update(werte)
    return basis


class StatementCompareTests(unittest.TestCase):
    def test_real_data_passes_and_is_stored(self):
        bericht, probleme = cs.sammeln()
        self.assertEqual(probleme, [])
        self.assertEqual(cs.AUSGABE.read_text(encoding='utf-8'), json.dumps(bericht, ensure_ascii=False, indent=1) + '\n')
        z = bericht['zahlen']
        self.assertGreater(z['nur_beweisintern'], 30)
        # 19.12.2026: 49 Aussagen aus den Skeletten von CatMapDynamics, OFFEN_CatMapDynamics und
        # SegmentationReconstruction (Zerlegung in bewiesene Teile und offene Tore; Änderungsprotokoll des Audits Nr. 15, 20).
        self.assertEqual(z['entfernt'], 50)
        # 13.12.2026: Die p=3-Eindeutigkeit (deriv_inv_sq_of_solution, sol_p3_unique) ergänzt zwei
        # Deklarationen in SszItem9Unterbestimmung; der Vergleich zählt jetzt 5 hinzugefügte.
        # 19.12.2026: 40 private Hilfsdeklarationen der bewiesenen Fassungen von MoebiusProducerReduction,
        # CatMapDynamics und FivePhaseTorusConjugacy (Nachtrag 19.12.2026 zur Herkunftsliste).
        # 19.12.2026, Nachmittag: 33 Hilfsdeklarationen der bewiesenen Fassung von SpiralScalingBounds (vorher 45).
        self.assertEqual(z['hinzugefuegt'], 78)
        # Hinzugefügte, entfernte und abweichende Deklarationen stehen namentlich fest (Reihenfolge gleichgültig): Eine neue muss berichtet und hier
        # eingetragen werden, statt still vorbeizulaufen. Die drei Abweichungen in SSZ-Einzelbezug/RadialCoverCertificate und die
        # zwei in SSZ-Operatoren/E067A2KonformBedingt sind dokumentierte Aussagekorrekturen vom 11.12.2026 (die Originale waren
        # nicht kompilierbar bzw. hatten falsche Aussagen; Originale, Grund und Gegenbeispiel stehen im Kopf der Fassungen);
        # SSZ-Traversalsegmente/DiscreteLaplacianExact ändert nur die Taktik im Rumpf von `dirichletRow`, nicht seinen Wert.
        dateien = bericht['dateien']
        self.assertEqual(sorted((d['modul'], n) for d in dateien for n in d['hinzugefuegt']),
                         sorted([('Mathverify/Mathverify.SszItem9Unterbestimmung', 'deriv_inv_sq_of_solution'),
                          ('Mathverify/Mathverify.SszItem9Unterbestimmung', 'sol_p3_original_claim_is_false'),
                          ('Mathverify/Mathverify.SszItem9Unterbestimmung', 'sol_p3_satisfies_quarter_mass'),
                          ('Mathverify/Mathverify.SszItem9Unterbestimmung', 'sol_p3_unique'),
                          ('SSZ-Einzelbezug/RadialCoverCertificate', 'grid_first_le_aux')] +
                         # 19.12.2026
                         [
            ('RH-PTATG/MoebiusProducerReduction', 'afOf'),
            ('RH-PTATG/MoebiusProducerReduction', 'afOf_apply_ne'),
            ('RH-PTATG/MoebiusProducerReduction', 'afOf_apply_zero'),
            ('RH-PTATG/MoebiusProducerReduction', 'afOf_dconv'),
            ('RH-PTATG/MoebiusProducerReduction', 'afSub_apply'),
            ('RH-PTATG/MoebiusProducerReduction', 'dconv_apply_ne'),
            ('RH-PTATG/MoebiusProducerReduction', 'dconv_apply_zero'),
            ('RH-PTATG/MoebiusProducerReduction', 'dconv_done_expand'),
            ('RH-PTATG/MoebiusProducerReduction', 'dconv_eq_af_mul'),
            ('RH-PTATG/MoebiusProducerReduction', 'muLe_add_muGt'),
            ('RH-PTATG/MoebiusProducerReduction', 'mu_zero'),
            ('RH-PTATG/MoebiusProducerReduction', 'reindex_triple'),
            ('RH-PTATG/MoebiusProducerReduction', "vaughanK_eq_sum_Icc'"),
            ('SSZ-V25/CatMapDynamics', 'catM_pow_entries'),
            ('SSZ-V25/CatMapDynamics', 'fourier_sum_index'),
            ('SSZ-V25/CatMapDynamics', 'fourier_sum_smul_coord'),
            ('SSZ-V25/CatMapDynamics', 'toCircle_sum'),
            ('SSZ-V25/FivePhaseTorusConjugacy', 'basisVR_entry'),
            ('SSZ-V25/FivePhaseTorusConjugacy', 'basisVR_mulVec_coe'),
            ('SSZ-V25/FivePhaseTorusConjugacy', 'conjUR_entry'),
            ('SSZ-V25/FivePhaseTorusConjugacy', 'conjUR_mulVec_coe'),
            ('SSZ-V25/FivePhaseTorusConjugacy', 'conjUR_mulVec_invR'),
            ('SSZ-V25/FivePhaseTorusConjugacy', 'conjUR_mul_invR'),
            ('SSZ-V25/FivePhaseTorusConjugacy', 'conjU_catM'),
            ('SSZ-V25/FivePhaseTorusConjugacy', 'conjU_fibQ'),
            ('SSZ-V25/FivePhaseTorusConjugacy', 'conjU_mulVec_inv'),
            ('SSZ-V25/FivePhaseTorusConjugacy', 'conjUinvR'),
            ('SSZ-V25/FivePhaseTorusConjugacy', 'conjUinvR_entry'),
            ('SSZ-V25/FivePhaseTorusConjugacy', 'conjUinvR_mulVec_coe'),
            ('SSZ-V25/FivePhaseTorusConjugacy', 'conjUinvR_mulVec_conjUR'),
            ('SSZ-V25/FivePhaseTorusConjugacy', 'conjUinvR_mul_conjUR'),
            ('SSZ-V25/FivePhaseTorusConjugacy', 'conjUinv_mulVec_conjU'),
            ('SSZ-V25/FivePhaseTorusConjugacy', 'goldBHR'),
            ('SSZ-V25/FivePhaseTorusConjugacy', 'goldBHR_sq_conjU'),
            ('SSZ-V25/FivePhaseTorusConjugacy', 'goldBHR_sq_eq'),
            ('SSZ-V25/FivePhaseTorusConjugacy', 'goldBHR_sq_mul_conjUR'),
            ('SSZ-V25/FivePhaseTorusConjugacy', 'goldBH_pow_fib_aux'),
            ('SSZ-V25/FivePhaseTorusConjugacy', 'goldBR_basisVR'),
            ('SSZ-V25/FivePhaseTorusConjugacy', 'intertwineR'),
            ('SSZ-V25/FivePhaseTorusConjugacy', 'mapMatR'),
            # 19.12.2026, Nachmittag: Hilfsdeklarationen der bewiesenen Fassung von SpiralScalingBounds
            ('SSZ-V25/SpiralScalingBounds', 'cos_ge_one_sub_sq_half'),
            ('SSZ-V25/SpiralScalingBounds', 'cosh_ge_one_add_sq_half'),
            ('SSZ-V25/SpiralScalingBounds', 'cutoff_iff_real'),
            ('SSZ-V25/SpiralScalingBounds', 'cutoff_lt_real'),
            ('SSZ-V25/SpiralScalingBounds', 'ge_of_hasDerivAt_nonneg_Icc'),
            ('SSZ-V25/SpiralScalingBounds', 'ge_of_hasDerivAt_nonneg_Ici'),
            ('SSZ-V25/SpiralScalingBounds', 'half_le_sqrt_three'),
            ('SSZ-V25/SpiralScalingBounds', 'hasDerivAt_tanh'),
            ('SSZ-V25/SpiralScalingBounds', 'kGolden_le_half'),
            ('SSZ-V25/SpiralScalingBounds', 'log_phi_lt_half'),
            ('SSZ-V25/SpiralScalingBounds', 'log_phi_lt_one'),
            ('SSZ-V25/SpiralScalingBounds', 'pi_lt_two_phi'),
            ('SSZ-V25/SpiralScalingBounds', 'sin_ge_cubic'),
            ('SSZ-V25/SpiralScalingBounds', 'sin_le_id'),
            ('SSZ-V25/SpiralScalingBounds', 'sinh_ge_cubic'),
            ('SSZ-V25/SpiralScalingBounds', 'sinh_ge_id'),
            ('SSZ-V25/SpiralScalingBounds', 'spiralPi_pos'),
            ('SSZ-V25/SpiralScalingBounds', 'spiralPi_strictAnti_aux'),
            ('SSZ-V25/SpiralScalingBounds', 'spiralPi_tendsto_pi_aux'),
            ('SSZ-V25/SpiralScalingBounds', 'sqrt_five_gt'),
            ('SSZ-V25/SpiralScalingBounds', 'sqrt_five_lt'),
            ('SSZ-V25/SpiralScalingBounds', 'sqrt_five_lt_nine_quarters'),
            ('SSZ-V25/SpiralScalingBounds', 'sqrt_one_add_sq_ge'),
            ('SSZ-V25/SpiralScalingBounds', 'sqrt_one_add_sq_le'),
            ('SSZ-V25/SpiralScalingBounds', 'tanh_ge_div_sqrt'),
            ('SSZ-V25/SpiralScalingBounds', 'tanh_le_id'),
            ('SSZ-V25/SpiralScalingBounds', 'tanh_lower5'),
            ('SSZ-V25/SpiralScalingBounds', 'tanh_lower_aux'),
            ('SSZ-V25/SpiralScalingBounds', 'tanh_nonneg'),
            ('SSZ-V25/SpiralScalingBounds', 'tanh_upper_aux'),
            ('SSZ-V25/SpiralScalingBounds', 'tendsto_sin_div_id_zero_right'),
            ('SSZ-V25/SpiralScalingBounds', 'tendsto_tanh_div_id_zero_right'),
            ('SSZ-V25/SpiralScalingBounds', 'upper_bound_poly'),
]))
        self.assertEqual(sorted((d['modul'], n) for d in dateien for n in d['entfernt']),
                         sorted([('Mathverify/Mathverify.SszItem9Unterbestimmung', 'sol_p3_satisfies')] +
                         # 19.12.2026: herausgelöste und nicht bewiesene Aussagen (offene Tore) sowie die ergänzten Voraussetzungen
                         [
            ('SSZ-V25/CatMapDynamics', 'catM4_ergodic'),
            ('SSZ-V25/CatMapDynamics', 'catM4_mixing'),
            ('SSZ-V25/CatMapDynamics', 'catMap_ergodic'),
            ('SSZ-V25/CatMapDynamics', 'catMap_mixing'),
            ('SSZ-V25/CatMapDynamics', 'goldBH_ergodic'),
            ('SSZ-V25/CatMapDynamics', 'goldBH_mixing'),
            ('SSZ-V25/CatMapDynamics', 'goldBH_sq_ergodic'),
            ('SSZ-V25/CatMapDynamics', 'goldBH_sq_mixing'),
            ('SSZ-V25/CatMapDynamics', 'torusMap_ergodic'),
            ('SSZ-V25/CatMapDynamics', 'torusMap_mixing'),
            ('SSZ-V25/OFFEN_CatMapDynamics', 'catM4_measurePreserving'),
            ('SSZ-V25/OFFEN_CatMapDynamics', 'catM_transpose_pow_ne_one'),
            ('SSZ-V25/OFFEN_CatMapDynamics', 'catMap_measurePreserving'),
            ('SSZ-V25/OFFEN_CatMapDynamics', 'goldBH_measurePreserving'),
            ('SSZ-V25/OFFEN_CatMapDynamics', 'goldBH_pow_fib_real'),
            ('SSZ-V25/OFFEN_CatMapDynamics', 'goldBH_sq_measurePreserving'),
            ('SSZ-V25/OFFEN_CatMapDynamics', 'mFourier_torusMap'),
            ('SSZ-V25/OFFEN_CatMapDynamics', 'relative_torus_lyapunov'),
            ('SSZ-V25/OFFEN_CatMapDynamics', 'torusHaar'),
            ('SSZ-V25/OFFEN_CatMapDynamics', 'torusHaar_isAddHaarMeasure'),
            ('SSZ-V25/OFFEN_CatMapDynamics', 'torusHaar_isProbabilityMeasure'),
            ('SSZ-V25/OFFEN_CatMapDynamics', 'torusMap'),
            ('SSZ-V25/OFFEN_CatMapDynamics', 'torusMap_add'),
            ('SSZ-V25/OFFEN_CatMapDynamics', 'torusMap_bijective'),
            ('SSZ-V25/OFFEN_CatMapDynamics', 'torusMap_continuous'),
            ('SSZ-V25/OFFEN_CatMapDynamics', 'torusMap_measurePreserving'),
            ('SSZ-V25/OFFEN_CatMapDynamics', 'torus_iterate_conjugacy'),
            ('SSZ-V25/SegmentationReconstruction', 'arcChord_even'),
            ('SSZ-V25/SegmentationReconstruction', 'arcChord_limit_pi'),
            ('SSZ-V25/SegmentationReconstruction', 'arcChord_limit_two'),
            ('SSZ-V25/SegmentationReconstruction', 'arcChord_quadratic'),
            ('SSZ-V25/SegmentationReconstruction', 'arcChord_scale'),
            ('SSZ-V25/SegmentationReconstruction', 'arcChord_second_order'),
            ('SSZ-V25/SegmentationReconstruction', 'arcHalf_eq_integral'),
            ('SSZ-V25/SegmentationReconstruction', 'chordHalf_eq_dist'),
            ('SSZ-V25/SegmentationReconstruction', 'invSeg_above_paperSub'),
            ('SSZ-V25/SegmentationReconstruction', 'invSeg_error_asymptotic'),
            ('SSZ-V25/SegmentationReconstruction', 'invSeg_tendsto_pi'),
            ('SSZ-V25/SegmentationReconstruction', 'logSpiral_deriv'),
            ('SSZ-V25/SegmentationReconstruction', 'paperSub_strictAnti'),
            ('SSZ-V25/SegmentationReconstruction', 'paperSub_tendsto_two'),
            ('SSZ-V25/SegmentationReconstruction', 'paperSub_value_zero'),
            ('SSZ-V25/SegmentationReconstruction', 'phiSeg_eq'),
            ('SSZ-V25/SegmentationReconstruction', 'phiSeg_tendsto_pi'),
            ('SSZ-V25/SegmentationReconstruction', 'spiral_curvature'),
            ('SSZ-V25/SegmentationReconstruction', 'spiral_deriv_deriv'),
            ('SSZ-V25/SegmentationReconstruction', 'spiral_hasDerivAt'),
            ('SSZ-V25/SegmentationReconstruction', 'spiral_speed'),
            ('SSZ-V25/SegmentationReconstruction', 'twoScale_arcChord'),
]))
        self.assertEqual(sorted((d['modul'], a['name'], a['art']) for d in dateien for a in d['abweichungen']), sorted([
            ('Mathverify/Mathverify.E067RH_Volterra', 'uMinus', 'Definition'),
            ('Mathverify/Mathverify.E067RH_Volterra', 'uPlus', 'Definition'),
            ('Mathverify/Mathverify.SpectralDiagnostics', 'neff_two_mode_bound', 'Aussage'),
            ('Mathverify/Mathverify.SszItem9Unterbestimmung', 'sol_p3', 'Definition'),
            ('Mathverify/Mathverify.SszItem9Unterbestimmung', 'sol_p3_initial', 'Aussage'),
            ('RH/VaughanIdentity', 'moebius_mul_moebius_mul_zeta', 'Aussage'),
            ('SSZ-Core/CarmenCore.RapidityChart', 'chart_measured_inverse', 'Aussage'),
            ('SSZ-Core/CarmenCore.RapidityChart', 'chart_reconstruct_common_scale', 'Aussage'),
            ('SSZ-Einzelbezug/RadialCoverCertificate', 'intervalAspect', 'Aussage'),
            ('SSZ-Einzelbezug/RadialCoverCertificate', 'liftToSphere', 'Aussage'),
            ('SSZ-Einzelbezug/RadialCoverCertificate', 'radialLower', 'Aussage'),
            # Korrekturfassung M1 (11.12.2026) gegen ihre historische Vorlage: `WeakGradient` ist die beabsichtigte
            # Korrektur der Testklasse (ein Token, `⊤` -> `∞`); die beiden Zieldefinitionen unterscheiden sich im
            # auschnittsweise verglichenen Rumpf nur durch den Namensraum `SSZPaper.Korrektur.`.
            ('SSZ-GM-Korrektur/korrektur.SSZAnalyticTargets', 'QuarticCompactnessTarget', 'Definition'),
            ('SSZ-GM-Korrektur/korrektur.SSZAnalyticTargets', 'WeakGradient', 'Definition'),
            ('SSZ-GM-Korrektur/korrektur.SSZQuarticPlateau', 'FinitePlateauTarget', 'Definition'),
            ('SSZ-GM/SSZAnalyticTargets', 'matterDistanceSq', 'Definition'),
            ('SSZ-GM/SSZAnalyticTargets', 'matterGradientSq', 'Definition'),
            ('SSZ-Operatoren/E067A2KonformBedingt', 'example 1', 'Aussage'),
            ('SSZ-Operatoren/E067A2KonformBedingt', 'example 2', 'Aussage'),
            ('SSZ-Traversalsegmente/DiscreteLaplacianExact', 'dirichletRow', 'Definition'),
            ('SSZ-V21/PhaseMass', 'massSq', 'Definition'),
            # 19.12.2026: berichtigte Aussagen (Änderungsprotokoll Nr. 13, 14, 15, 19, 20) und `radius_from_sigma`
            # (nur Beweisform: Term statt Taktikblock; Aussage wortgleich).
            ('RH-PTATG/MoebiusProducerReduction', 'vaughanK_eq_sum_Icc', 'Aussage'),
            ('SSZ-V25/CatMapDynamics', 'torus_iterate_conjugacy', 'Aussage'),
            ('SSZ-V25/FivePhaseTorusConjugacy', 'torus_conjugacy_catM', 'Aussage'),
            ('SSZ-V25/FivePhaseTorusConjugacy', 'torus_conjugacy_fibQ', 'Aussage'),
            ('SSZ-V25/OFFEN_CatMapDynamics', 'torusMap_ergodic', 'Aussage'),
            ('SSZ-V25/OFFEN_CatMapDynamics', 'torusMap_mixing', 'Aussage'),
            ('SSZ-V25/SegmentationReconstruction', 'arcChord_eq', 'Aussage'),
            ('SSZ-V25/SpiralScalingCorrections', 'radius_from_sigma', 'Aussage'),
            ('SSZ-V25/SpiralScalingCorrections', 'scaling_threshold_shifts', 'Aussage'),
            # 19.12.2026, Nachmittag, SpiralScalingBounds: neun nur Beweisform (`:= by` im Skelett, Term statt
            # Taktikblock in der Fassung; Aussage wortgleich) und eine Korrektur: `paper_cutoff_insoluble` mit der
            # ergänzten Voraussetzung `0 < s₀` (Korrektureintrag in module.json, SpiralScalingBoundsErratum).
            ('SSZ-V25/SpiralScalingBounds', 'cutoff_iff', 'Aussage'),
            ('SSZ-V25/SpiralScalingBounds', 'cutoff_max', 'Aussage'),
            ('SSZ-V25/SpiralScalingBounds', 'log_goldenRatio_pos', 'Aussage'),
            ('SSZ-V25/SpiralScalingBounds', 'paper_cutoff_insoluble', 'Aussage'),
            ('SSZ-V25/SpiralScalingBounds', 'spiralPi_ne_two_phi', 'Aussage'),
            ('SSZ-V25/SpiralScalingBounds', 'spiralPi_strictAnti', 'Aussage'),
            ('SSZ-V25/SpiralScalingBounds', 'spiralPi_tendsto_pi', 'Aussage'),
            ('SSZ-V25/SpiralScalingBounds', 'tanh_lower', 'Aussage'),
            ('SSZ-V25/SpiralScalingBounds', 'tanh_upper', 'Aussage'),
            ('SSZ-V25/SpiralScalingBounds', 'two_phi_ne_pi', 'Aussage')]))
        self.assertEqual((z['mit_abweichung'], z['abweichungen']), (19, 39))

    def test_only_proof_changes_are_silent(self):
        a = 'theorem foo (x : ℕ) : x + 0 = x := by\n  simp\n'
        b = 'theorem foo (x : ℕ) : x + 0 = x := by\n  rw [Nat.add_zero]\n'
        self.assertEqual(cs.vergleichen(a, b)['abweichungen'], [])
        self.assertEqual(cs.bewerten(zeile(korrekturarten=['Beweis'])), [])

    def test_statement_change_needs_declaration_or_statement_correction(self):
        a = 'theorem foo (x : ℕ) (h : x > 0) : x + 0 = x := by\n  simp\n'
        b = 'theorem foo (x : ℕ) : x + 0 = x := by\n  simp\n'
        self.assertEqual(cs.vergleichen(a, b)['abweichungen'][0]['name'], 'foo')
        for arten in (['Beweis'], []):
            self.assertTrue(any('Aussage abweichend' in f for f in cs.bewerten(zeile(korrekturarten=arten, abweichungen=[{'name': 'foo'}]))))
        self.assertEqual(cs.bewerten(zeile(korrekturarten=['Beweis', 'Deklaration'], abweichungen=[{'name': 'foo'}])), [])
        self.assertEqual(cs.bewerten(zeile(korrekturarten=['Aussage'], abweichungen=[{'name': 'foo'}])), [])

    def test_declaration_set_needs_statement_correction(self):
        a = 'theorem foo : (1 : ℕ) = 1 := by rfl\ntheorem bar : (2 : ℕ) = 2 := by rfl\n'
        self.assertEqual(cs.vergleichen(a, 'theorem foo : (1 : ℕ) = 1 := by rfl\n')['entfernt'], ['bar'])
        fehler = cs.bewerten(zeile(korrekturarten=['Deklaration'], entfernt=['bar']))
        self.assertTrue(any('Deklarationsmenge' in f for f in fehler))
        self.assertEqual(cs.bewerten(zeile(korrekturarten=['Aussage'], entfernt=['bar'])), [])

    def test_definition_body_is_part_of_the_statement(self):
        a = 'def f (n : ℕ) : ℕ := ∑ i : Fin 3, n ^ 2 + n\n'
        b = 'def f (n : ℕ) : ℕ := ∑ i : Fin 3, (n ^ 2 + n)\n'
        funde = cs.vergleichen(a, b)['abweichungen']
        self.assertEqual([(x['name'], x['art']) for x in funde], [('f', 'Definition')])
        self.assertTrue(cs.bewerten(zeile(korrekturarten=['Beweis'], abweichungen=funde)))
        kommentar = '/- Erläuterung. -/\ndef f (n : ℕ) : ℕ := ∑ i : Fin 3, n ^ 2 + n  -- Summe\n'
        self.assertEqual(cs.vergleichen(a, kommentar)['abweichungen'], [])

    def test_bookkeeping_rules(self):
        self.assertTrue(cs.bewerten(zeile(bytegleich=True, korrekturarten=['Beweis'])))
        self.assertTrue(cs.bewerten(zeile()))
        self.assertEqual(cs.bewerten(zeile(bytegleich=True)), [])

    def test_tampered_original_is_rejected(self):
        bericht, _ = cs.sammeln()
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            for datei in ('forschung/module.json', 'forschung/belege/quittung.json', 'forschung/belege/herkunft-20261210.json'):
                (base / datei).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(ROOT / datei, base / datei)
            for e in bericht['dateien']:
                for feld in ('repo', 'original'):
                    ziel = base / e[feld]
                    ziel.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(ROOT / e[feld], ziel)
            self.assertEqual(cs.sammeln(base)[1], [])
            opfer = base / bericht['dateien'][0]['original']
            opfer.write_bytes(opfer.read_bytes() + b'\n')
            with self.assertRaisesRegex(SystemExit, 'Vorlage weicht von ihrem Hash ab'):
                cs.sammeln(base)

    def test_examples_werden_in_reihenfolge_verglichen(self):
        # Anlass (11.12.2026): Ein Korrekturvorschlag änderte zwei `example`-Aussagen; der Abgleich sah nur benannte Deklarationen.
        vorlage = 'theorem a : True := by trivial\n\nexample : (1 : ℕ) + 1 = 2 := by norm_num\nexample : (2 : ℕ) > 1 := by norm_num\n'
        fassung = vorlage.replace('(2 : ℕ) > 1', '(2 : ℕ) > 2')
        self.assertEqual(cs.vergleichen(vorlage, vorlage)['abweichungen'], [])
        self.assertEqual([x['name'] for x in cs.vergleichen(vorlage, fassung)['abweichungen']], ['example 2'])
        mehr = fassung + 'example : True := by trivial\n'
        self.assertEqual(cs.vergleichen(vorlage, mehr)['hinzugefuegt'], ['example 3'])
        self.assertEqual(cs.vergleichen(mehr, vorlage)['entfernt'], ['example 3'])
        zeile = dict(repo='x', bytegleich=False, korrekturarten=['Beweis'], **cs.vergleichen(vorlage, fassung))
        self.assertEqual(cs.bewerten(zeile), ['Aussage abweichend in als beweisintern gefuehrter Datei: x'])
        self.assertEqual(cs.bewerten(dict(zeile, korrekturarten=['Aussage'])), [])
        # ein Kommentar, der mit "example" beginnt, ist keins
        self.assertEqual(cs.vergleichen(vorlage.replace('theorem a', '/- example : False := by sorry -/\ntheorem a'), vorlage)['beispiele'], [2, 2])

    def test_set_option_zeile_gehoert_zur_naechsten_deklaration(self):
        # Anlass: `set_option linter.unusedVariables false in` vor einem Satz galt als Rumpfänderung der vorigen Definition.
        vorlage = ('noncomputable def cN (w r : ℝ) : ℝ := r * Real.exp (-w * r)\nset_option linter.unusedVariables false in\n'
                   'theorem t (w : ℝ) : cN w 1 = Real.exp (-w) := by simp [cN]\n\ndef d : ℕ :=\n  set_option maxRecDepth 4000 in\n  1 + 1\n')
        fassung = ('noncomputable def cN (w r : ℝ) : ℝ := r * Real.exp (-w * r)\n\ntheorem t (w : ℝ) : cN w 1 = Real.exp (-w) := by rw [cN]; simp\n'
                   '\ndef d : ℕ :=\n  set_option maxRecDepth 5000 in\n  1 + 1\n')
        self.assertEqual(cs.vergleichen(vorlage, fassung)['abweichungen'], [])          # eingerückte Zeile im Rumpf bleibt Rumpf
        self.assertEqual([x['name'] for x in cs.vergleichen(vorlage, fassung.replace('(-w * r)', '(-w + r)', 1))['abweichungen']], ['cN'])


if __name__ == '__main__':
    unittest.main()
