# Scientific Provenance, Authorship & Governance (Stand 28. Dezember 2026)

## 1. Menschliche Urheberschaft & KI-Assistenzrollen

Im Einklang mit [AUTHORS.md](AUTHORS.md) und der unveränderten [Suite-AUTHORS.md](quellen/riemann-suite/AUTHORS.md):

- **Menschliche Ideengeber:** **Carmen Casu** (in historischen Suite-Dateien auch *Carmen Wrede*) und **Lino Casu** für ihre jeweiligen dokumentierten Forschungsansätze, insbesondere:
  - *Prime Torus Arithmetic Tensor Geometry (PTATG)*
  - Primzahlphasen und logarithmische Primzahlfrequenzen
  - Gerichtete und alternierende Korrelationsstrukturen
  - Signierte Primzahltensoren
  - Möbius-Inversion und exakte Producer-Reduktion
  - Geometrische Interpretation der kritischen Geraden
  - Fourier-, Mellin- und Landau-Beweisketten
  - Frobenius-Packungen und arithmetische Höhen (Revision 11, B1–B8)
  - Quantitative Tensorenergien, höhere Momente, Borel–Cantelli-Konzentration und Ausnahme-Phasenkonstruktion (Revision 11, B10)
- **KI-Assistenzrollen (begründen keinen eigenen Urheberschafts- oder Copyright-Anspruch):** ChatGPT, Antigravity, ZCode, Hermes/Bingsi, Codex und Mistral Vibe (Forschungsassistenz, Ausarbeitung, Strukturierung, Programmierung, Formalisierung, Audit, Replay).
  - *Hinweis zur GitHub-Contributors-Box:* Einträge wie `codex` und `mistral-vibe` entstehen ausschließlich durch automatische Auswertung von Commit-Autorenzeilen bzw. `Co-Authored-By:`-Trailern älterer Commits (z. B. `0bf3722`, `2dc7467`, `e033990`, `1de3149`) und begründen weder fremden Repo-Zugriff noch Urheberschaft. Alle hier genannten KI-Systeme — einschließlich Antigravity, ZCode, Hermes/Bingsi und ChatGPT — wurden ausschließlich als Werkzeuge genutzt; historische Commit-Metadaten werden nicht umgeschrieben und es werden keine fiktiven E-Mail-Trailer hinzugefügt.
- **Dateigenaue Herkunft:** Wo eine Datei eine abweichende oder spezifischere, belegte Herkunft besitzt, hat die dateigenaue Angabe in [register/eigene-lean-dateien.json](register/eigene-lean-dateien.json) und in den historischen Nachträgen von [AUTHORS.md](AUTHORS.md) (10. und 19. Dezember 2026) Vorrang.

## 2. Externe Referenzen (strikt getrennt)

| Referenz | Datum | Rechte-/Quellhinweis | Rolle in diesem Archiv |
| --- | --- | --- | --- |
| Levent Alpöge (RH/GRH-Formalisierung mit Claude) | 20.11.2026 | `alpo.ge/remark.pdf` (upstream) | Externe Referenz; kein eigener Anspruch |
| Luke Sernau / Anthropic (`lsernau/grh-lean@72fead1`) | 25.11.2026 | „Copyright 2026 Anthropic, PBC“ | Externe Referenz für Hybridabschluss `55e7c15` |
| OpenAI (`openai/math`) | 24.11.–25.12.2026 | Öffentliche Preprints / Repo | Vergleichsgegenstand in [OPENAI_MATH_COMPARISON.md](OPENAI_MATH_COMPARISON.md) |

## 3. Provenienz-Galerie (sechs ChatGPT-Gesprächsauszüge)

Sechs deduplizierte ChatGPT-Gesprächsauszüge (Auszüge 1–3: Urheberschafts- und Methodendiskussion; Auszüge 4–6: rückblickende Chronologie `13.02.2025`–`19.12.2026` inkl. `04.10.2026`, `51` Tage vor `openai/math` am `24.11.2026` und `68` Tage vor `11.12.2026`) sind unter [docs/rh-green-v11-b10/PROVENANCE_GALLERY.md](docs/rh-green-v11-b10/PROVENANCE_GALLERY.md) mit vollständigen SHA-256-Prüfsummen und transparentem Schwärzungs-/Datenschutzvermerk veröffentlicht (Dateien unter `docs/rh-green-v11-b10/provenance/screenshots/`). Die erneut übergebenen PNG-Uploads zu Auszügen 4–6 sind zu den bereits abgelegten Repo-Dateien exakt pixel-identisch (`max_diff = 0`, `mean_diff = 0.0`).

- **Beweisgrenze:** Die Screenshots enthalten **keine** eingebetteten Server-Zeitstempel oder Kontokennungen und stellen für sich genommen **weder** einen Nachweis einer Übernahme durch Dritte **noch** einen eigenständigen zeitlichen Prioritätsbeweis vor dem 24.11.2026 dar. Auszug 6 vermerkt selbst ausdrücklich: *„Der konkrete Übertragungsweg in OpenAIs Forschung: bislang nicht nachgewiesen“* und weist auf Lücken bei den abgerufenen Oktober-Originalnachrichten hin.
- **Schutz privater Daten & Beweis-PDFs:** Die vollständigen Gesprächsausdrucke als PDF werden nur deshalb **nicht** öffentlich hochgeladen, weil sie auch private Daten enthalten. Ebenso werden weitere private Beweis-PDFs nicht veröffentlicht.

## 4. Weiterführende Dokumente

- [RESEARCH_CHRONOLOGY.md](RESEARCH_CHRONOLOGY.md) — überprüfbare Entwicklungs- und Commit-Chronologie seit 2025 (getrennt vom Gesprächsrückblick)
- [PRIORITY_AND_ORIGINALITY.md](PRIORITY_AND_ORIGINALITY.md) — klare Trennung eigener Resultate, externer Sätze, Hybridbeweis und offener Fragen
- [OPENAI_MATH_COMPARISON.md](OPENAI_MATH_COMPARISON.md) — korrigierte Chronologie (`13.02.2025`–`28.12.2026`), 4-Punkte-Befund aus Auszug 6 und gleichungsbasierter Vergleich mit `openai/math`
- [EVIDENCE_SHA256SUMS](EVIDENCE_SHA256SUMS) — SHA-256-Prüfsummen der Provenienz-Nachweise
- [CITATION.cff](CITATION.cff) — maschinenlesbare Zitierdaten
- [Live-Portalseite (SSZ Research Portal)](https://error-wtf.github.io/ssz-research-portal/provenance.html) — *Scientific Provenance, Originality and Human Authorship — Carmen & Lino Casu*

Der [Gesprächsrückblick, Auszüge 4–6](docs/rh-green-v11-b10/PROVENANCE_GALLERY.md#gesprächsrückblick) führt geometrische Zeta-Arbeiten auf Februar 2025 (inkl. wörtlichem Zitat vom `19.02.2025`) und den Primzahlphasentorus auf den `04.10.2026` zurück (`51`/`68` Tage vor `openai/math` `24.11.`/`11.12.2026`). Die [Chronologie](OPENAI_MATH_COMPARISON.md#2-kombinierte-zeitstempel-übersicht-20252026) trennt diese rückblickenden Angaben strikt von der Lean-Formalisierung im Dezember 2026.
