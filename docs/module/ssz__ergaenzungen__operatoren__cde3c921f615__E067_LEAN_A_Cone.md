# E067_LEAN_A_Cone.lean

- Quelle: [eigen/ssz/ergaenzungen/operatoren/cde3c921f615/E067_LEAN_A_Cone.lean](../../eigen/ssz/ergaenzungen/operatoren/cde3c921f615/E067_LEAN_A_Cone.lean)
- Herkunft im Arbeitsbestand: `beweise/lean_extractor/src/Mathverify/E067_LEAN_A_Cone.lean`; Zuordnung: SSZ-Ergänzung: operatoren.
- SHA-256: `cde3c921f615d14ca14a9b201367f3e68f5a8a4a7ebbdef8970fe1636a29ad57`; Arbeitsstand (mtime, UTC): `nicht belegt`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `E067LeanA`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 4 Theorem-Einträge | [`E067_LEAN_A_Cone`](../../eigen/ssz/ergaenzungen/operatoren/cde3c921f615/E067_LEAN_A_Cone.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-Operatoren__E067_LEAN_A_Cone.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-Operatoren__E067_LEAN_A_Cone.json) |

## Fachliche Einordnung

Verwendet Homogenität der Determinante eines Dreierblocks und setzt die konkret angenommene Relation zwischen K und G ein. Der Ausschluss weiterer Wurzeln hängt vom Symbolansatz und den Nichtsingularitätsprämissen ab.

## Einzelaussagen

### `det_smul_three` · theorem

[Original, Zeile 18](../../eigen/ssz/ergaenzungen/operatoren/cde3c921f615/E067_LEAN_A_Cone.lean#L18). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem det_smul_three (K : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) :
    Matrix.det (c • K) = c ^ 3 * Matrix.det K
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um).

### `symbol_under_identity` · theorem

[Original, Zeile 25](../../eigen/ssz/ergaenzungen/operatoren/cde3c921f615/E067_LEAN_A_Cone.lean#L25). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem symbol_under_identity (K G : Matrix (Fin 3) (Fin 3) ℝ) (fh ν : ℝ)
    (hG : G = fh • K) :
    Matrix.det (ν^2 • K - G) = (ν^2 - fh) ^ 3 * Matrix.det K
```

Im Beweisskript sichtbar: `subst` (eliminiert eine Variable über eine Gleichheit); `rw` (schreibt mit angegebenen Gleichheiten um).

### `no_other_roots` · theorem

[Original, Zeile 33](../../eigen/ssz/ergaenzungen/operatoren/cde3c921f615/E067_LEAN_A_Cone.lean#L33). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem no_other_roots (K G : Matrix (Fin 3) (Fin 3) ℝ) (fh ν : ℝ)
    (hK : Matrix.det K ≠ 0) (hG : G = fh • K) (hν : ν^2 ≠ fh) :
    Matrix.det (ν^2 • K - G) ≠ 0
```

Im Beweisskript sichtbar: `subst` (eliminiert eine Variable über eine Gleichheit); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

### `Z_positivity` · theorem

[Original, Zeile 44](../../eigen/ssz/ergaenzungen/operatoren/cde3c921f615/E067_LEAN_A_Cone.lean#L44). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem Z_positivity (φ : ℝ) (hφ : 2 - φ > 0) :
    0 < 1 / (2 - φ) + 3 / (2 * (2 - φ) ^ 2)
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `rw` (schreibt mit angegebenen Gleichheiten um).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
