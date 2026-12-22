# Verbindliche Agentenanweisungen

Vor jeder Forschungs-, Review-, Formalisierungs-, Verifikations- oder Veröffentlichungsaktion
sind [`docs/SCIENTIFIC_INTEGRITY.md`](docs/SCIENTIFIC_INTEGRITY.md),
[`docs/METHODIK.md`](docs/METHODIK.md) und [`docs/REPRODUZIEREN.md`](docs/REPRODUZIEREN.md)
zu lesen und anzuwenden. Für semantische Abdeckungsaudits gilt zusätzlich
[`forschung/abdeckung/AUDIT_LEITFADEN.md`](forschung/abdeckung/AUDIT_LEITFADEN.md).

- „Fitness“ bedeutet mathematische und methodische Tragfähigkeit, niemals Parameter-Fitting.
- Die acht Prinzipien Zero Fitting, Anti-Circularity, Independent Derivation, Fixed-Input
  Validation, Predictive Validation, No Post-hoc Adjustment, Independent Verification und
  Falsification First sind bei jeder neuen oder geänderten Aussage einzeln zu prüfen.
- Quellenrevision, Hashes, Toolchain, Paketrevisionen, Parameter, Datenauswahl und
  Akzeptanzkriterien vor der Validierung einfrieren. Änderungen nur als neue Revision.
- Keine zu beweisende Aussage direkt oder indirekt als Voraussetzung verwenden. Bedingte
  Consumers, Modellidentitäten, numerische Untersuchungen und physikalische Postulate getrennt
  ausweisen.
- Abweichungen, Gegenbeispiele, Negativkontrollen und fehlgeschlagene Compiles dokumentieren,
  nicht durch nachträgliche Anpassung beseitigen.
- Reproduktion aus versionierten Eingaben in einem frischen Prozess nachweisen. Koordinator,
  Subagent und externe Drittprüfung nicht gleichsetzen.
- Reviews enthalten eine achtzeilige Integritätsprüfung mit Status, Severity, Evidenzstufe,
  Fundstelle und Maßnahme. Offene P0/P1-Befunde blockieren `verified`.
- Reine Mathematik darf Predictive Validation als begründet nicht anwendbar einstufen; daraus
  folgt keine empirische Vorhersage oder physikalische Uhrenselektion.
- Keine Zugangsdaten lesen oder ausgeben, keine privaten lokalen Pfade veröffentlichen und keine
  unkontrollierten kostenpflichtigen Schleifen starten.
- Offene mathematische Probleme und ursprüngliche Zieltypen bleiben unverändert offen, bis ein
  tatsächlicher gültiger Nachweis vorliegt. Historische und widerlegte Fassungen bleiben
  gekennzeichnet.
