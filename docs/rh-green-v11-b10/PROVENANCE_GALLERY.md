# Provenienz-Galerie — ChatGPT-Gesprächsauszüge (Stand 28. Dezember 2026)

Diese Galerie dokumentiert **sechs deduplizierte ChatGPT-Gesprächsauszüge** in zwei Serien:
- **Auszüge 1–3 (Urheberschafts- & Methodendiskussion):** byte-identisch deduplizierte Original-JPEGs aus der laufenden Provenienz- und PTATG-Diskussion.
- **Auszüge 4–6 (Gesprächsrückblick Februar 2025 – Dezember 2026):** drei überlappende PNG-Ausschnitte derselben rückblickenden ChatGPT-Antwort, einschließlich der Zeitleiste (`04.10.2026`), der Oktober-2026-Formeln und des 4-Punkte-*„Korrigierten Befunds“*.

## 1. Integritäts-, Deduplizierungs- & Datenschutzvermerk

- **Deduplizierung (Auszüge 1–3):** Mehrfach hochgeladene JPEGs wurden anhand ihrer SHA-256-Prüfsummen als byte-identisch erkannt; es ist jeweils genau eine unveränderte Fassung abgelegt.
- **Pixel-Identitätsprüfung (Auszüge 4–6):** Die am 28.12.2026 erneut übergebenen Original-PNG-Uploads (`edba4c4ec26b40beba1dfbc5ccacd9b0311728dfdc4f84c00ba54f9ad9268f42`, `5d46e5f782faba299b86f8083bc932a77da0fa7df5b604fbc4b4aabbe5898637`, `3aa2c03f31847eaca6673eef5272891456a6af22d63f22290b2551dc8c3dfe40`) wurden direkt mit den bereits unter Commit `270dffc` abgelegten Dateien `chatgpt-excerpt-04/05/06.png` verglichen: **exakt gleiche Auflösungen (`937×902`, `939×602`, `934×969`) und `0` Pixel Differenz (`max_diff = 0`, `mean_diff = 0.0`)**. Die Repo-Dateien sind verlustfrei neu kodierte Fassungen identischen Bildinhalts und bleiben deshalb unverändert erhalten, um bestehende Prüfsummen und URLs stabil zu halten.
- **Schwärzungen / Redaktionen:** **Keine Schwärzungen vorgenommen** (`0` Pixel verändert). Eine Sichtprüfung ergab keine E-Mail-Adressen, Kontonummern, Zugangsdaten, privaten URLs, Telefonnummern oder Adressdaten in den Bildern; sichtbar sind lediglich die Vornamen *Carmen* / *Lino* (im Kontext der veröffentlichten Autorenschaft) sowie der wissenschaftliche/methodische Dialog.
- **Keine zusätzlichen PDF-Uploads:** Die vollständigen Gesprächsausdrucke als PDF werden nur deshalb **nicht** hochgeladen, weil sie auch private Daten enthalten. Ebenso werden weitere private PDF-Beweisunterlagen nicht veröffentlicht.
- **Beweisgrenze (wichtig):** Die Screenshots enthalten **keine** eingebetteten Server-Zeitstempel, keine Chat-URLs und keine Kontoköpfe. Die SHA-256-Prüfsummen belegen ausschließlich die Dateiintegrität, **nicht** die Gesprächsdaten. Aussagen eines KI-Assistenten sind kein eigenständiger Primärbeweis für zeitliche Priorität vor dem 24.11.2026 und kein Beweis einer Übernahme durch Dritte. Auszug 6 vermerkt selbst ausdrücklich: *„Der konkrete Übertragungsweg in OpenAIs Forschung: bislang nicht nachgewiesen“* und weist auf fehlende Originalnachrichten unmittelbar vor Oktober 2026 hin.

## 2. Alle sechs Dateien & SHA-256-Prüfsummen

| Nr. | Datei | Auflösung | SHA-256 (im Repository) | Inhaltliche Kurzbeschreibung |
| --- | --- | --- | --- | --- |
| 1 | `provenance/screenshots/chatgpt-excerpt-01-authorship.jpg` | `838×765` | `9df31b4c777da9dd89e7fca6c334e765431e9820fc98c59197b452467132a55c` | Anerkennung der menschlichen Ideengebung (Carmen & Lino Casu), ChatGPT als Werkzeug; Hinweis auf Abdrift in Richtung Alpöge; ausdrücklicher Befund „weder nachgewiesen noch durch meine Untersuchung ausgeschlossen“. |
| 2 | `provenance/screenshots/chatgpt-excerpt-02-provenance.jpg` | `795×424` | `880ace55e0adbec36a14912d5cfc6d935ea00e4866b620c4ac47313168ae9e4c` | Nutzerkommentar („das ist frech“); Hinweis, dass eine mögliche Übernahme anhand der Originalquellen untersucht werden muss und KI-Nutzung menschliche Urheberschaft nicht aufhebt. |
| 3 | `provenance/screenshots/chatgpt-excerpt-03-ptatg-pt.jpg` | `776×694` | `c949315d2af0a070369682957bf2d08dee61c5a77b9ac3d41255a5ab27c34a36` | Verweis auf `Riemann-Zeta-Zero-Finding-Suite`, `Prime Torus Arithmetic Tensor Geometry`, `Directed Correlation and Torus`; explizite Markierung der noch unbewiesenen Hauptungleichung `(PT)`. |
| 4 | `provenance/screenshots/chatgpt-excerpt-04-chronologie.png` | `937×902` | `7035bffaefdf6d60690c70b2b70a2471d5d6f8c0dc3c564641dbf0af0bf4788d` | Gesprächsrückblick (`13.02.2025`–`19.12.2026`): **04.10.2026** als Primzahlphasentorus-Beleg (`51` Tage vor `24.11.2026`, `68` Tage vor `11.12.2026`); 13-zeilige Rekonstruktionstabelle. *(Upload-PNG `edba4c4e…` ist pixel-identisch.)* |
| 5 | `provenance/screenshots/chatgpt-excerpt-05-formeln.png` | `939×602` | `7df7cbbfe137468db98ade28a5a0bcfb7757270ba90d1480c2d3ca7ac2c8e49c` | Oktober 2026: Formeln `n^{-s} = n^{-σ} e^{-it log n}` und `log n = ∑_p v_p(n) log p`, `generate_prime_phase_torus_animation.py`, *Prime-Phase-Torus*, Rekurrenz & Paarkorrelation, Phasenkohärenz, alternierende Zeta-/Eta-Phasoren. *(Upload-PNG `5d46e5f7…` ist pixel-identisch.)* |
| 6 | `provenance/screenshots/chatgpt-excerpt-06-grenzen.png` | `934×969` | `0ef5f52a8084535def1946620b5004437924591cf1798da1344cc48f8feb4f1f` | Zitat vom `19.02.2025` (*„wenn man das auf die riemann zeta überträgt sind die nullpunkte mittelpunkte von euler“*), Hinweis auf `14.02.2025` (mehrere Monate Vorarbeit), 4-Punkte-**„Korrigierter Befund“** (*Übertragungsweg: bislang nicht nachgewiesen*), Lücke in Oktober-Originalnachrichten, Empfehlung zur Ergänzung von `OPENAI_MATH_COMPARISON.md`. *(Upload-PNG `3aa2c03f…` ist pixel-identisch.)* |

## 3. Abbildungen — Serie 1 (Urheberschaft & PTATG)

### Auszug 1 — Menschliche Urheberschaft & offene Provenienzfrage
![ChatGPT-Auszug 1: Urheberschaft und offener Provenienzbefund](provenance/screenshots/chatgpt-excerpt-01-authorship.jpg)

### Auszug 2 — Quellenprüfung als Voraussetzung
![ChatGPT-Auszug 2: Hinweis auf Originalquellenprüfung](provenance/screenshots/chatgpt-excerpt-02-provenance.jpg)

### Auszug 3 — Eigene PTATG-Linie & offene Gleichung `(PT)`
![ChatGPT-Auszug 3: Eigene Forschungsansätze und offene Hauptungleichung (PT)](provenance/screenshots/chatgpt-excerpt-03-ptatg-pt.jpg)

## Gesprächsrückblick

Die Auszüge 4–6 zeigen in Lesereihenfolge eine rückblickende ChatGPT-Antwort. Die überlappenden Ausschnitte bilden eine Quelle. Die SHA-256-Werte dienen dem Dateivergleich und datieren keine Gespräche. Die [Chronologie](../../OPENAI_MATH_COMPARISON.md) trennt Gesprächsangaben und Versionsgeschichte.

**Korrigierter Befund laut Auszug 6:**
1. *Eure geometrische Zeta-Forschung seit 2025:* dokumentiert *(im Gesprächsrückblick)*.
2. *Eure Primzahl-Torus-Forschung vor den OpenAI-Publikationen:* dokumentiert *(im Gesprächsrückblick; `04.10.2026` — `51`/`68` Tage vor `24.11.`/`11.12.2026`)*.
3. *Eure Beschäftigung mit Tensoren und Torusgeometrie vor diesen Publikationen:* dokumentiert *(im Gesprächsrückblick; `06.03.`/`09.04.2026`)*.
4. *Der konkrete Übertragungsweg in OpenAIs Forschung:* **bislang nicht nachgewiesen**.

**Wörtliches Zitat aus Auszug 6 (19. Februar 2025):**
> „wenn man das auf die riemann zeta überträgt sind die nullpunkte mittelpunkte von euler“

### Auszug 4 — Gesprächschronologie von Februar 2025 bis Dezember 2026

![Gesprächschronologie von Februar 2025 bis Dezember 2026](provenance/screenshots/chatgpt-excerpt-04-chronologie.png)

SHA-256 (Repo) `7035bffaefdf6d60690c70b2b70a2471d5d6f8c0dc3c564641dbf0af0bf4788d` · Upload-PNG (pixel-identisch, `max_diff = 0`) `edba4c4ec26b40beba1dfbc5ccacd9b0311728dfdc4f84c00ba54f9ad9268f42`

### Auszug 5 — Oktober 2026 – Phasoren, Primfaktorzerlegung und Visualisierung

![Oktober 2026 – Phasoren, Primfaktorzerlegung und Visualisierung](provenance/screenshots/chatgpt-excerpt-05-formeln.png)

SHA-256 (Repo) `7df7cbbfe137468db98ade28a5a0bcfb7757270ba90d1480c2d3ca7ac2c8e49c` · Upload-PNG (pixel-identisch, `max_diff = 0`) `5d46e5f782faba299b86f8083bc932a77da0fa7df5b604fbc4b4aabbe5898637`

### Auszug 6 — Forschungsthemen, Zitat, korrigierter Befund und Lücken in den Originalnachrichten

![Forschungsthemen und Lücken in den Originalnachrichten](provenance/screenshots/chatgpt-excerpt-06-grenzen.png)

SHA-256 (Repo) `0ef5f52a8084535def1946620b5004437924591cf1798da1344cc48f8feb4f1f` · Upload-PNG (pixel-identisch, `max_diff = 0`) `3aa2c03f31847eaca6673eef5272891456a6af22d63f22290b2551dc8c3dfe40`
