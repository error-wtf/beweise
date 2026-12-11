# CheckScope.lean

- Quelle: [eigen/ssz/ergaenzungen/arbeitsfassungen/14b7f8e14ab0/CheckScope.lean](../../eigen/ssz/ergaenzungen/arbeitsfassungen/14b7f8e14ab0/CheckScope.lean)
- Herkunft im Arbeitsbestand: `physics/mathverify-physics-scope.t81uujdg/diagnostics/CheckScope.lean`; Zuordnung: SSZ-Ergänzung: arbeitsfassungen.
- SHA-256: `14b7f8e14ab09fe1cb52cb7aac727fda405ec2561330d9d8996e2f3f15940541`; Arbeitsstand (mtime, UTC): `2026-11-24T10:54:04.664252+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `SSZCounterexamples`, `TraversalRecurrenceScope`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 0 Theorem-Einträge | [`CheckScope`](../../eigen/ssz/ergaenzungen/arbeitsfassungen/14b7f8e14ab0/CheckScope.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-ArbeitsFassungen__CheckScope.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-ArbeitsFassungen__CheckScope.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `<anonym:6>` · example

[Original, Zeile 6](../../eigen/ssz/ergaenzungen/arbeitsfassungen/14b7f8e14ab0/CheckScope.lean#L6). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : (∀ w kr : ℝ, anisotropic w kr 0 0 = metric w kr 0 0) ∧
    metric 1 0 1 0 = 0 ∧ anisotropic 1 0 1 0 ≠ 0
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `<anonym:9>` · example

[Original, Zeile 9](../../eigen/ssz/ergaenzungen/arbeitsfassungen/14b7f8e14ab0/CheckScope.lean#L9). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : (∀ x y t : ℝ, coupledForm (x+t) (y-t) = coupledForm x y) ∧
    coupledForm 0 1 ≠ coupledForm 0 0
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `<anonym:12>` · example

[Original, Zeile 12](../../eigen/ssz/ergaenzungen/arbeitsfassungen/14b7f8e14ab0/CheckScope.lean#L12). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : (∀ x y : ℝ, sqNorm (step (1/2) (x,y)) = sqNorm (x,y)) → False
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `<anonym:17>` · example

[Original, Zeile 17](../../eigen/ssz/ergaenzungen/arbeitsfassungen/14b7f8e14ab0/CheckScope.lean#L17). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example (n : ℕ) : (step 1)^[n] ((1,0) : ℝ × ℝ) = ((n : ℝ)+1, (n : ℝ))
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
