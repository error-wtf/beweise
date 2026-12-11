# CheckRadial.lean

- Quelle: [eigen/ssz/ergaenzungen/operatoren/eecd7b34b3b4/CheckRadial.lean](../../eigen/ssz/ergaenzungen/operatoren/eecd7b34b3b4/CheckRadial.lean)
- Herkunft im Arbeitsbestand: `physics/mathverify-closure.j159fyv5/ssz-radial/CheckRadial.lean`; Zuordnung: SSZ-Ergänzung: operatoren.
- SHA-256: `eecd7b34b3b4ae2975a197b3aafa0802c54414ab553b031d36a422b43a9e04c8`; Arbeitsstand (mtime, UTC): `2026-11-24T10:39:56.269155+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `E067B2A3Radial`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 0 Theorem-Einträge | [`CheckRadial`](../../eigen/ssz/ergaenzungen/operatoren/eecd7b34b3b4/CheckRadial.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-Operatoren__CheckRadial.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-Operatoren__CheckRadial.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `<anonym:5>` · example

[Original, Zeile 5](../../eigen/ssz/ergaenzungen/operatoren/eecd7b34b3b4/CheckRadial.lean#L5). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example {f h p φ : ℝ → ℝ} {r df dh dp dφ : ℝ}
    (hf : HasDerivAt f df r) (hh : HasDerivAt h dh r)
    (hp : HasDerivAt p dp r) (hφ : HasDerivAt φ dφ r) (hfh : 0 < f r * h r) :
    HasDerivAt (a3 f h p φ)
      (((df * h r + f r * dh) / (2 * Real.sqrt (f r * h r))) *
        (p r * r ^ 2 / 4 - r * (2 - φ r) / 2) +
      Real.sqrt (f r * h r) * (dp * r ^ 2 / 4 + p r * r / 2 - (2 - φ r) / 2 + r * dφ / 2)) r
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `<anonym:15>` · example

[Original, Zeile 15](../../eigen/ssz/ergaenzungen/operatoren/eecd7b34b3b4/CheckRadial.lean#L15). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : (fun x : ℝ => x) 1 = (fun _ : ℝ => (1 : ℝ)) 1 ∧
    deriv (fun x : ℝ => x) 1 ≠ deriv (fun _ : ℝ => (1 : ℝ)) 1
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit); `rw` (schreibt mit angegebenen Gleichheiten um); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `<anonym:22>` · example

[Original, Zeile 22](../../eigen/ssz/ergaenzungen/operatoren/eecd7b34b3b4/CheckRadial.lean#L22). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : ¬ DifferentiableAt ℝ (q (fun x => x ^ 2) (fun _ => 1)) 0
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
