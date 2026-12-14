# D049 · Dualität der Geschwindigkeitsbeträge

Grundlage ist *Dual Velocities in Segmented Spacetime – Escape, Fall and Gravitational Redshift* von Carmen N. Wrede, Lino P. Casu und Bingsi. Der SHA-256-Wert des sechsseitigen Originals ist `bd6c5f68b107c36f744540aaa3816d24590bf2b1e85b22884212592718897e6f`. Alle sechs gerenderten Seiten wurden mit den Textauszügen verglichen. Die Seitenzahlen beziehen sich auf das PDF und die Zeilenangaben auf das zu D049 registrierte Extrakt. Die Sätze im Modul `DualVelocities` stehen im Namensraum `SSZ.D049`.

## Aussagebereich

Die Lichtgeschwindigkeit c und der Schwarzschildradius rs sind positiv. Der Radius r liegt im Außenraum r > rs. Die Vorschrift auf S. 2 spricht von v ≥ c. In den Implikationen genügt v > 0 für den Betrag der Fallgeschwindigkeit. Die strikte Ungleichung v > c wird aus dem Abgleich hergeleitet. Die Gleichsetzung der Faktoren bleibt eine Modellannahme (D049-C015).

Für den Newtonschen Ausdruck werden G, M, r und c positiv angesetzt. Die Substitution rs = 2GM/c² erscheint direkt im Typ von `newton_escape`. Sie liefert √(2GM/r) = c√(rs/r). Diese Umrechnung benötigt noch keine Einschränkung auf den Außenraum.

## Herleitung und Grenzfälle

Im Abstract auf S. 1 tragen beide Faktoren die Potenz +1/2. Ab S. 2 und in §2.3 stehen die Kehrwerte der Wurzeln. Der Zahlenwert eines Faktors ändert sich bei der Kehrwertbildung. Die Gleichheit der beiden Faktoren ist jedoch äquivalent zur Gleichheit der beiden Wurzeln. Der Beweis behandelt beide Schreibweisen ausdrücklich.

Da 0 < rs < r, gilt 1 − rs/r > 0. Die rechte Wurzel ist positiv, also muss bei Gleichheit auch die linke Wurzel positiv sein. Dies erzwingt 1 − (c/v)² > 0. Damit ist das Quadrieren beider Wurzeln legitim. Der Nachweis verhindert, dass die Totalisierung der reellen Wurzel und der Division in Lean unerlaubte Lösungen erzeugt.

Aus (c/v)² = rs/r folgt (v/c)² = r/rs. Wegen v/c > 0 liefert die positive Wurzel v/c = √(r/rs) > 1. Umgekehrt erfüllt v = c√(r/rs) die ursprüngliche Gleichheit. Für jedes äußere r gibt es genau ein v > c mit dieser Eigenschaft. Das ist ein allgemeiner Nichtvakuumsnachweis. Aus √(rs/r)√(r/rs) = 1 folgt das normierte und das unnormierte Produkt.

Ohne Vorzeichenfestlegung ließe die quadratische Gleichung auch den negativen Ast zu. Beispielsweise würden c = rs = 1, r = 4 und v = −2 die Faktoren gleichsetzen, aber das Produkt wäre −1. Bei v = c verschwindet der Nenner des linken Faktors, bei r = rs der des rechten. Kein Satz über den Abgleich schließt den Horizont ein. Die algebraische Identität für die zwei positiv definierten Wurzelterme gilt auch für 0 < r ≤ rs. Das ist keine physikalische Fortsetzung der Rotverschiebungsformel.

## Zuordnung

| Aussage | Fundstelle | Präziser Beleg |
|---|---|---|
| D049-C001 | S. 1, Z. 8–12 | `abstract_duality` für die gedruckten Wurzeln und `product_of_matching` für die Abgleichsform im Haupttext |
| D049-C010 | S. 2, Z. 68–70 | `product_of_matching` aus dem Abgleich |
| D049-C012 | S. 2, §2.1, Z. 85–92 | `escape` und `newton_escape` mit der Substitution für rs |
| D049-C016 | S. 3, §2.3, Z. 114–128 | `fall_ratio_of_matching` für Verhältnis und strikte Ungleichung |
| D049-C017 | S. 3, §2.3, Z. 132–140 | `duality_of_matching` für beide Produktgleichungen |
| D049-C033 | S. 6, §5, Z. 252–258 | `product_of_matching` für die wiederholte algebraische Aussage |

Die Unterteilung in Korollare bildet die unterschiedlichen logischen Schlüsse des Manuskripts ab. C010 und C033 verweisen auf denselben Satz. `matching_iff` und `unique_match` liefern die Umkehrung und Eindeutigkeit. Der allgemeine Beweis `matched_duality` stellt die vier Schlussfolgerungen zusammen. Mehrere Fundstellen bedeuten keine unabhängigen Beweise desselben Phänomens.

Der mathematische Befund ist eine Reparametrisierung unter vorgegebenem Abgleich. Er ergibt weder eine dynamische Herleitung des Postulats noch die Beseitigung einer physikalischen Singularität oder die Gleichheit sämtlicher GR-Vorhersagen. Die Tabellen auf S. 4 und die Energieaussagen auf S. 5 gehören nicht zum Aussagebereich dieser Beweise.

## Modulprüfung

Am 13. Dezember 2026 akzeptierte Lean 4.35.0-rc4 mit `-DwarningAsError=true` alle unten stehenden Sätze. Mathlib-Revision `2da3ab0a20dc0c66f56a557e37df39f7d36cb953`. Jedes `#print axioms` lieferte ausschließlich `propext`, `Classical.choice` und `Quot.sound`. Ein unabhängiger Export aller elf Namen und `nanoda_bin` ergaben exakt dieselben elf Sätze unter denselben drei zulässigen Axiomen. Geprüfter Quellhash `756d5e0d32fd0b9d966157633d9496ed3c956c2da4ef2a30b121856fa7a64df4`. Der Modultest allein belegt keine Repository-Freigabe.

### Elaborierte Typen

```lean
@SSZ.D049.newton_escape : ∀ {c r G M : ℝ},
  0 < c → 0 < G → 0 < M → 0 < r → √(2 * G * M / r) = SSZ.D049.escape c (2 * G * M / c ^ 2) r
@SSZ.D049.fall_gt : ∀ {c rs r : ℝ}, 0 < c → 0 < rs → rs < r → c < SSZ.D049.fall c rs r
@SSZ.D049.product : ∀ {rs r : ℝ}, 0 < rs → 0 < r → ∀ (c : ℝ), SSZ.D049.escape c rs r * SSZ.D049.fall c rs r = c ^ 2
@SSZ.D049.of_roots : ∀ {c rs r v : ℝ},
  0 < c → 0 < rs → rs < r → 0 < v → √(1 - (c / v) ^ 2) = √(1 - rs / r) → v = SSZ.D049.fall c rs r
@SSZ.D049.matching_iff : ∀ {c rs r v : ℝ},
  0 < c → 0 < rs → rs < r → 0 < v → (SSZ.D049.gammaS c v = SSZ.D049.gammaGR rs r ↔ v = SSZ.D049.fall c rs r)
@SSZ.D049.unique_match : ∀ {c rs r : ℝ},
  0 < c → 0 < rs → rs < r → ∃! v, c < v ∧ SSZ.D049.gammaS c v = SSZ.D049.gammaGR rs r
@SSZ.D049.matched_duality : ∀ {c rs r v : ℝ},
  0 < c →
    0 < rs →
      rs < r →
        0 < v →
          SSZ.D049.gammaS c v = SSZ.D049.gammaGR rs r →
            v / c = √(r / rs) ∧ c < v ∧ SSZ.D049.escape c rs r / c * (v / c) = 1 ∧ SSZ.D049.escape c rs r * v = c ^ 2
@SSZ.D049.abstract_duality : ∀ {c rs r v : ℝ},
  0 < c → 0 < rs → rs < r → 0 < v → √(1 - (c / v) ^ 2) = √(1 - rs / r) → SSZ.D049.escape c rs r * v = c ^ 2
@SSZ.D049.product_of_matching : ∀ {c rs r v : ℝ},
  0 < c → 0 < rs → rs < r → 0 < v → SSZ.D049.gammaS c v = SSZ.D049.gammaGR rs r → SSZ.D049.escape c rs r * v = c ^ 2
@SSZ.D049.fall_ratio_of_matching : ∀ {c rs r v : ℝ},
  0 < c → 0 < rs → rs < r → 0 < v → SSZ.D049.gammaS c v = SSZ.D049.gammaGR rs r → v / c = √(r / rs) ∧ c < v
@SSZ.D049.duality_of_matching : ∀ {c rs r v : ℝ},
  0 < c →
    0 < rs →
      rs < r →
        0 < v →
          SSZ.D049.gammaS c v = SSZ.D049.gammaGR rs r →
            SSZ.D049.escape c rs r / c * (v / c) = 1 ∧ SSZ.D049.escape c rs r * v = c ^ 2
```
