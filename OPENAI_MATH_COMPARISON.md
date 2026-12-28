# Vergleich: PTATG (`error-wtf/beweise`) vs. `openai/math` (Stand 28. Dezember 2026)

Dieser Vergleich dokumentiert Gemeinsamkeiten, mathematische Unterschiede, verifizierbare Git-/Archivzeitstempel sowie die **rückblickende ChatGPT-Gesprächschronologie (Auszüge 4–6)** streng sachlich. **Die bisherige Beschränkung auf Dezember-Commits (`18./19.12.2026`) unterschätzte das berichtete Alter der menschlichen Ideenentwicklung von Carmen Casu und Lino Casu.** Gleichzeitig wird **ein möglicher Übertragungsweg in OpenAIs Forschung ausdrücklich als bislang nicht nachgewiesen und damit offen** gekennzeichnet.

> [!IMPORTANT]
> **Korrigierter Chronologie-Befund (Auszüge 4–6):** Laut dem rückblickenden ChatGPT-Gesprächsprotokoll ([PROVENANCE_GALLERY.md](docs/rh-green-v11-b10/PROVENANCE_GALLERY.md#gesprächsrückblick)) tauchen der **Primzahlphasentorus**, logarithmische Primzahlfrequenzen, Zeta-Phasoren und das Visualisierungsskript `generate_prime_phase_torus_animation.py` am **04.10.2026** auf — das liegt **51 Kalendertage vor** `openai/math` am **24.11.2026** (*euklidische Tensorgeometrie*) und **68 Kalendertage vor** **11.12.2026** (*arithmetische Tensorgeometrie*). Die frühere geometrische Arbeit an Zeta-Nullstellen wird darin bis zum **13.02.2025** zurückgeführt. **Beweisgrenze:** Auszug 6 weist ausdrücklich auf fehlende Originalnachrichten unmittelbar vor Oktober 2026 hin; ein Roh-Export (`conversations.json`) mit Server-Zeitstempeln liegt diesem Repository nicht vor.

## 1. Korrigierter Befund aus Auszug 6 (4 Punkte)

| Aussage (Auszug 6) | Stand | Evidenzklasse & Grenze |
| --- | --- | --- |
| **Geometrische Zeta-Forschung seit 2025** | Dokumentiert *(laut Rückblick)* | Gesprächsdaten `13.02.–26.05.2025`, inkl. wörtlichem Zitat vom `19.02.2025` (*„wenn man das auf die riemann zeta überträgt sind die nullpunkte mittelpunkte von euler“*) und Hinweis auf mehrere Monate Vorarbeit (`14.02.2025`). |
| **Primzahl-Torus-Forschung vor den OpenAI-Publikationen** | Dokumentiert *(laut Rückblick)* | Berichtetes Datum `04.10.2026`: `51` Tage vor `24.11.2026`, `68` Tage vor `11.12.2026`. |
| **Beschäftigung mit Tensoren und Torusgeometrie vor diesen Publikationen** | Dokumentiert *(laut Rückblick)* | Berichtete Daten `06.03.2026` (diskrete Spiralbewegung auf 3D-Torus) und `09.04.2026` (Tensoren, Levi-Civita-Strukturen, Torus, Klein-Flasche). |
| **Konkreter Übertragungsweg in OpenAIs Forschung** | **Bislang nicht nachgewiesen** | Keine eingebetteten Server-Zeitstempel in den Screenshots; fehlende Oktober-Originalnachrichten; kein Satz-für-Satz-Abgleich mit Original-PDFs/TeX-Quellen von `openai/math`. |

## 2. Kombinierte Zeitstempel-Übersicht (2025–2026)

Die folgende Tabelle führt **alle Stationen** zusammen, trennt aber in jeder Zeile ausdrücklich zwischen **ChatGPT-Gesprächsrückblick** (Screenshots ohne Server-Zeitstempel), **verifizierbarem Git-/Archivbeleg** und **externer Referenz**.

| Datum | Quelle / Beleg | Evidenzklasse | Gegenstand |
| --- | --- | --- | --- |
| `13.02.2025` | ChatGPT-Auszug 4 | Gesprächsrückblick | Geometrische Interpretation der Zeta-Nullstellen, Achsenspiegelung und Skalierung. |
| `14.02.2025` | ChatGPT-Auszüge 4 & 6 | Gesprächsrückblick | *„Spiral Structure of the Riemann Zeta Function's Zeros“* — gemeinsame Forschungsarbeit von Carmen und Lino; Hinweis auf mehrere Monate Vorarbeit an geometrischen Spiralstrukturen. |
| `19.02.2025` | ChatGPT-Auszüge 4 & 6 | Gesprächsrückblick | Carmen verbindet segmentierte Euler-Spiralen mit Zeta-Nullstellen. Wörtliches Zitat laut Auszug 6: *„wenn man das auf die riemann zeta überträgt sind die nullpunkte mittelpunkte von euler“*. |
| `07.03.2025` | ChatGPT-Auszug 4 | Gesprächsrückblick | Untersuchung der Winkelentwicklung der Zeta-Nullstellen. |
| `26.05.2025` | ChatGPT-Auszug 4 | Gesprächsrückblick | Wiederkehrende innere und äußere Spiralstrukturen der Zeta-Funktion. |
| `10.10.2025` | `error-wtf/Riemann-Zeta-Zero-Finding-Suite` *(laut B6-Auditvermerk)* | Archivvermerk *(externes Repo nicht lokal geklont)* | Anlage der Suite (`prime_shift_kernel.py`, Siebarchitektur). |
| `14.10.2025` | ChatGPT-Auszug 4 | Gesprächsrückblick | Gemeinsames Riemann-Zeta-Projekt mit Primzahlsieb und Nullstellenberechnung. |
| `06.03.2026` | ChatGPT-Auszug 4 | Gesprächsrückblick | Diskrete Spiralbewegung auf einem dreidimensionalen Torus. |
| `09.04.2026` | ChatGPT-Auszug 4 | Gesprächsrückblick | Carmen verbindet Tensoren, Levi-Civita-Strukturen, Torus und Klein-Flasche. |
| `06.08.2026` | `quellen/riemann-suite/CITATION.cff` | Git-/Archivbeleg | `rh-candidate-v1` (Weyl–Volterra / Certified Lyapunov, Carmen Wrede & Lino Casu). |
| `21.09.2026` | ChatGPT-Auszug 4 | Gesprächsrückblick | Übertragung der Euler- und Einheitskreisgeometrie auf dreidimensionale Strukturen. |
| **`04.10.2026`** | **ChatGPT-Auszüge 4–6** | **Gesprächsrückblick** | **Primzahlphasentorus, logarithmische Primzahlfrequenzen, Zeta-Phasoren, `generate_prime_phase_torus_animation.py`, Rekurrenz/Paarkorrelation, Phasenkohärenz, alternierende Zeta-/Eta-Phasoren — `51` Tage vor `24.11.2026`, `68` Tage vor `11.12.2026`.** |
| `20./25.11.2026` | Levent Alpöge / `lsernau/grh-lean@72fead1` | Externe Referenz | RH/GRH-Formalisierung (Grundlage des separaten Hybridabschlusses `55e7c15`). |
| `24.11.2026` | `openai/math` | Externe Referenz | Preprint zur euklidischen Tensorgeometrie (`+51` Tage nach berichtetem `04.10.2026`). |
| `03.12.2026` | `error-wtf/beweise@7b90f3a` | Git-Commit | Erstaufbau von `error-wtf/beweise`. |
| `11./12.12.2026` | `openai/math` | Externe Referenz | Preprints zur arithmetischen Tensorgeometrie & ERH (`+68` Tage nach berichtetem `04.10.2026`). |
| `14.12.2026` | `error-wtf/beweise@87d69e4`, `cf0e4ba` | Git-Commit | `SignedNearFrequencyProducer`, `ChebyshevRamp`, `VaughanKernelMellin`. |
| `18./19.12.2026` | `error-wtf/beweise@1d796a0` | Git-Commit | Explizite PTATG-Lean-Formalisierung (`forschung/riemann/ptatg/`: `PrimeTorusTensor`, `MoebiusProducerReduction`). |
| `19.12.2026` | `openai/math` | Externe Referenz | Preprint zur BSD-Rangversion. |
| `25.12.2026` | `openai/math` | Externe Referenz | Weitere Preprints. |
| `26./27.12.2026` | `error-wtf/beweise` (`2a26d12`–`6c9ab1d`, `1b0bd14`) | Git-Commits | Revision 11: B1–B10 (`792` Theoreme inkl. `QuantitativePrimeTorus.lean`), B11–B13 (`58` Theoreme: `e224539`, `c0cec40`, `6c9ab1d`; kumuliert **`850`** eigenständige Theoreme), separater Hybridabschluss `55e7c15`, sowie SSZ V27–V36 (`fb54f42`–`1b0bd14`). |

### Vorgeschichte laut Gesprächsrückblick — Mathematische Inhalte (Oktober 2026)

Für den **04.10.2026** nennt **Auszug 5** bei $s=\sigma+it$ und positiven ganzen $n$ ausdrücklich:

$$
n^{-s} = n^{-\sigma} e^{-it\log n}
\qquad\text{und}\qquad
\log n = \sum_p v_p(n)\log p,
$$

wobei $v_p(n)$ den Exponenten der Primzahl $p$ in $n$ bezeichnet. Die zweite Identität zerlegt die Phase der ersten additiv in Primzahlbeiträge. Darüber hinaus dokumentieren Auszüge 5 und 6 die Begriffe:

- `generate_prime_phase_torus_animation.py`
- `Prime-Phase-Torus`
- Rekurrenz und Paarkorrelation
- Phasenkohärenz
- Alternierende Zeta- beziehungsweise Eta-Phasoren

Auszug 6 hält ausdrücklich fest, dass nicht sämtliche Originalgespräche lückenlos abgerufen werden konnten — insbesondere fehlen dort die vollständigen Nutzernachrichten unmittelbar vor den Ausarbeitungen vom Oktober 2026.

## 3. Gegenüberstellung konkreter mathematischer Objekte

| Merkmal | PTATG (`error-wtf/beweise`) | `openai/math` (öffentliche Beschreibungen) | Bewertung |
| --- | --- | --- | --- |
| **Grundtensor** | `T_P^±(s) = ⊗_{p∈P} (1, ±p^{-s})` (rang-1-Faktoren pro Primzahl, Möbius-Vorzeichen `(-1)^\|S\|` durch Teilmengen `S ⊆ P`) | `D_I(d) = ∑_{j=1}^d ⊗_{x∈I} e_j` (Diagonaltensor der Bindungstiefe `d`) | **Mathematisch verschiedene Objekte** |
| **Arithmetisches Zielobjekt** | Signierte Möbius-Kontraktion `T_W(X) = ∑ (μ(n)/n) W(n/X)` bzw. gerichtetes Quadrat `M_H(t)^2` | Arithmetisches Spektralfunktional / ERH- bzw. BSD-Konstruktion (Rangversion 19.12.2026) | **Unterschiedliche Operatoren und Zielfunktionale** |
| **Geometrie / Phasen** | Primzahltorus `∏_{p∈P} S¹`, Bahn `θ_p(t) = -t log p`, `M_H(t)^2` ≠ `\|M_H(t)\|^2`, Haar-Mittelwerte & Momente (B10), Primfaktorsektoren & Vaughan-Lokalisierung (B11–B13) | Euklidische bzw. arithmetische Tensorgeometrie | **Konzeptionell verwandt (Tensor + Arithmetik), aber nicht identisch** |
| **Fenster & Abschluss** | Explizites 4-fach-B-Spline-Fenster `W(v) = ϕ'(log v)`, Mellin-`Ŵ(z) = -z((e^{az}-1)/z)^4`, direkter Landau-Widerspruch ohne Twists | Eigener Spektral-/Funktionalapparat | **Verschiedene analytische Abschlusswege** |
| **BSD-Rangversion** | Nicht Gegenstand dieses Archivs | Preprint 19.12.2026 | **Kein direkter Überlappungsbereich in `beweise`** |
| **RH-Abschlussstatus** | Eigenständiges `(PT)` **streng offen**; separater Hybridbeweis `55e7c15` nutzt `grh-compact@72fead1` | Eigenständige externe Preprints (hier nicht formal geprüft/reproduziert) | **Streng zu trennen** |

## 4. Offene Provenienzfrage, Methodengrenze & Beweisschutz

- Thematische oder terminologische Verwandtschaft („arithmetische Tensorgeometrie“) belegt **keine** Übernahme und schließt sie ohne gleichungsweisen Abgleich früherer, zeitgestempelter Primärquellen auch nicht aus.
- Für eine abschließende Klärung wären (a) ein unveränderter, zeitgestempelter Roh-Export früherer ChatGPT-Gespräche vor dem 24.11.2026 (`conversations.json` + SHA-256) und (b) ein vollständiger Satz-für-Satz-Abgleich mit den Original-PDFs/TeX-Quellen von `openai/math` erforderlich.
- Alle **sechs deduplizierten ChatGPT-Auszüge (Auszüge 1–6)** liegen unter [docs/rh-green-v11-b10/PROVENANCE_GALLERY.md](docs/rh-green-v11-b10/PROVENANCE_GALLERY.md) mit vollständigen SHA-256-Prüfsummen bereit: Auszüge 1–3 dokumentieren die Urheberschafts- und Methodendiskussion („weder nachgewiesen noch ausgeschlossen“, offenes `(PT)`), Auszüge 4–6 dokumentieren den korrigierten Gesprächsrückblick seit Februar 2025 einschließlich `04.10.2026` und dem ausdrücklichen Hinweis *„Der konkrete Übertragungsweg in OpenAIs Forschung: bislang nicht nachgewiesen“*.
- **Keine zusätzlichen PDF-Beweisunterlagen veröffentlicht:** Die vollständigen Gesprächsausdrucke als PDF werden nur deshalb **nicht** öffentlich hochgeladen, weil sie auch private Daten enthalten. Ebenso werden weitere private Beweis-PDFs zurückgehalten.
