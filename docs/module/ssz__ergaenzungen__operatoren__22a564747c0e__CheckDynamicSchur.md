# CheckDynamicSchur.lean

- Quelle: [eigen/ssz/ergaenzungen/operatoren/22a564747c0e/CheckDynamicSchur.lean](../../eigen/ssz/ergaenzungen/operatoren/22a564747c0e/CheckDynamicSchur.lean)
- Herkunft im Arbeitsbestand: `physics/mathverify-round3.9ts40r61/ssz-dynamic/CheckDynamicSchur.lean`; Zuordnung: SSZ-Ergänzung: operatoren.
- SHA-256: `22a564747c0e0fb40d00d756465d4a336abb05deac4ca950655a187e2320d996`; Arbeitsstand (mtime, UTC): `2026-11-24T11:27:04.028953+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `DynamicSchurEquivalence`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 0 Theorem-Einträge | [`CheckDynamicSchur`](../../eigen/ssz/ergaenzungen/operatoren/22a564747c0e/CheckDynamicSchur.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-Operatoren__CheckDynamicSchur.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-Operatoren__CheckDynamicSchur.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `<anonym:6>` · example

[Original, Zeile 6](../../eigen/ssz/ergaenzungen/operatoren/22a564747c0e/CheckDynamicSchur.lean#L6). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example (t : ℝ) : (pencil t).det = (t-1)*(t-3)
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `<anonym:7>` · example

[Original, Zeile 7](../../eigen/ssz/ergaenzungen/operatoren/22a564747c0e/CheckDynamicSchur.lean#L7). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : separateRoot = 3/2 ∧ (pencil separateRoot).det ≠ 0
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `<anonym:8>` · example

[Original, Zeile 8](../../eigen/ssz/ergaenzungen/operatoren/22a564747c0e/CheckDynamicSchur.lean#L8). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : pivot 2 = 0 ∧ (pencil 2).det ≠ 0
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `<anonym:9>` · example

[Original, Zeile 9](../../eigen/ssz/ergaenzungen/operatoren/22a564747c0e/CheckDynamicSchur.lean#L9). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : (hiddenPencil 2).det = 0 ∧ hiddenPencil 2 *ᵥ (![0,1] : Fin 2 → ℝ) = 0
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
