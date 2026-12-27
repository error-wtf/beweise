# Vergleich: PTATG (`error-wtf/beweise`) vs. `openai/math` (Stand 27. Dezember 2026)

Dieser Vergleich dokumentiert Gemeinsamkeiten, mathematische Unterschiede und belegte Veröffentlichungsdaten streng sachlich. **Eine mögliche Übernahme oder Beeinflussung wird ausdrücklich als offene Provenienzfrage behandelt**, solange keine hinreichenden zeitgestempelten Primärbelege vorliegen.

## 1. Zeitstempel-Übersicht

| Datum | Quelle | Gegenstand |
| --- | --- | --- |
| 10.10.2025 | `error-wtf/Riemann-Zeta-Zero-Finding-Suite` *(laut B6-Auditvermerk)* | Anlage der Suite (`prime_shift_kernel.py`, Siebarchitektur). |
| 06.08.2026 | `quellen/riemann-suite/CITATION.cff` | `rh-candidate-v1` (Weyl–Volterra / Certified Lyapunov, Carmen Wrede & Lino Casu). |
| 24.11.2026 | `openai/math` | Preprint zur euklidischen Tensorgeometrie. |
| 11./12.12.2026 | `openai/math` | Preprints zur arithmetischen Tensorgeometrie & ERH. |
| 18./19.12.2026 | `error-wtf/beweise` (`1d796a0`) | `forschung/riemann/ptatg/` (`PrimeTorusTensor`, `MoebiusProducerReduction`). |
| 19.12.2026 | `openai/math` | Preprint zur BSD-Rangversion. |
| 25.12.2026 | `openai/math` | Weitere Preprints. |
| 26./27.12.2026 | `error-wtf/beweise` (`2a26d12`–`B10`) | Revision 11 (B1–B10): Höhenkalkül, Graph-Lifts, Frobenius-Packungen, Katz, Lubin–Tate, B-Spline-Fenster & quantitative Primzahltensor-Momente. |

### Vorgeschichte laut Gesprächsrückblick

Der Dezember-Eintrag datiert die hier verglichene Lean-Formalisierung. Wann Carmen Casu und Lino Casu die Ideen entwickelten, lässt sich daraus allein nicht ablesen. Der [Gesprächsrückblick, Auszüge 4–6](docs/rh-green-v11-b10/PROVENANCE_GALLERY.md#gesprächsrückblick) nennt folgende frühere Stationen.

| Berichtetes Datum | Thema laut Rückblick |
| --- | --- |
| 13.–19.02.2025 | Geometrie, Spiegelung und Skalierung der Zeta-Nullstellen, gemeinsame Spiralarbeit und Carmens Bezug zu segmentierten Euler-Spiralen |
| 07.03. und 26.05.2025 | Winkelentwicklung sowie innere und äußere Spiralen |
| 14.10.2025 | Primzahlsieb und Berechnung von Nullstellen |
| 06.03. und 09.04.2026 | Diskrete Spirale auf einem Torus, anschließend Tensoren, Levi-Civita-Strukturen und Klein-Flasche |
| 21.09.2026 | Euler- und Einheitskreisgeometrie in drei Dimensionen |
| **04.10.2026** | **Primzahlphasentorus, logarithmische Primzahlfrequenzen, Zeta-Phasoren und Visualisierung** |

Für Oktober nennt Auszug 5 bei $s=\sigma+it$ und positiven ganzen $n$ die Formeln $n^{-s}=n^{-\sigma}e^{-it\log n}$ und $\log n=\sum_{p}v_p(n)\log p$. Dabei bezeichnet $v_p(n)$ den Exponenten der Primzahl $p$ in $n$. Die zweite Formel zerlegt die Phase der ersten in Beiträge der Primzahlen. Erwähnt werden auch `generate_prime_phase_torus_animation.py`, Rekurrenz, Paarkorrelation, Phasenkohärenz und alternierende Phasoren.

Auszug 6 weist auf fehlende Originalnachrichten aus Oktober hin. Die Datierung bleibt eine rückblickende Angabe. Weder der damalige Stand des Skripts noch eine vollständige PTATG-Ausarbeitung im Oktober, eine Priorität oder ein Übertragungsweg zu OpenAI sind damit belegt.

## 2. Gegenüberstellung konkreter mathematischer Objekte

| Merkmal | PTATG (`error-wtf/beweise`) | `openai/math` (öffentliche Beschreibungen) | Bewertung |
| --- | --- | --- | --- |
| **Grundtensor** | `T_P^±(s) = ⊗_{p∈P} (1, ±p^{-s})` (rang-1-Faktoren pro Primzahl, Möbius-Vorzeichen `(-1)^\|S\|` durch Teilmengen `S ⊆ P`) | `D_I(d) = ∑_{j=1}^d ⊗_{x∈I} e_j` (Diagonaltensor der Bindungstiefe `d`) | **Mathematisch verschiedene Objekte** |
| **Arithmetisches Zielobjekt** | Signierte Möbius-Kontraktion `T_W(X) = ∑ (μ(n)/n) W(n/X)` bzw. gerichtetes Quadrat `M_H(t)^2` | Arithmetisches Spektralfunktional / ERH- bzw. BSD-Konstruktion (Rangversion 19.12.2026) | **Unterschiedliche Operatoren und Zielfunktionale** |
| **Geometrie / Phasen** | Primzahltorus `∏_{p∈P} S¹`, Bahn `θ_p(t) = -t log p`, `M_H(t)^2` ≠ `\|M_H(t)\|^2`, Haar-Mittelwerte & Momente (B10) | Euklidische bzw. arithmetische Tensorgeometrie | **Konzeptionell verwandt (Tensor + Arithmetik), aber nicht identisch** |
| **Fenster & Abschluss** | Explizites 4-fach-B-Spline-Fenster `W(v) = ϕ'(log v)`, Mellin-`Ŵ(z) = -z((e^{az}-1)/z)^4`, direkter Landau-Widerspruch ohne Twists | Eigener Spektral-/Funktionalapparat | **Verschiedene analytische Abschlusswege** |
| **BSD-Rangversion** | Nicht Gegenstand dieses Archivs | Preprint 19.12.2026 | **Kein direkter Überlappungsbereich in `beweise`** |
| **RH-Abschlussstatus** | Eigenständiges `(PT)` **streng offen**; separater Hybridbeweis `55e7c15` nutzt `grh-compact@72fead1` | Eigenständige externe Preprints (hier nicht formal geprüft/reproduziert) | **Streng zu trennen** |

## 3. Offene Provenienzfrage & Methodengrenze

- Thematische oder terminologische Verwandtschaft („arithmetische Tensorgeometrie“) belegt **keine** Übernahme und schließt sie ohne gleichungsweisen Abgleich früherer, zeitgestempelter Primärquellen auch nicht aus.
- Für eine abschließende Klärung wären (a) ein unveränderter, zeitgestempelter Roh-Export früherer ChatGPT-Gespräche vor dem 24.11.2026 (`conversations.json` + SHA-256) und (b) ein vollständiger Satz-für-Satz-Abgleich mit den Original-PDFs/TeX-Quellen von `openai/math` erforderlich.
- Die ersten drei unter [docs/rh-green-v11-b10/PROVENANCE_GALLERY.md](docs/rh-green-v11-b10/PROVENANCE_GALLERY.md) abgelegten Screenshots zeigen die laufende Urheberschaftsdiskussion und bestätigen explizit diesen offenen Befund („weder nachgewiesen noch ausgeschlossen“).
