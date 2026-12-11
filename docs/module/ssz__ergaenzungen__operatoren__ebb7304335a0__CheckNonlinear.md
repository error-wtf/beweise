# CheckNonlinear.lean

- Quelle: [eigen/ssz/ergaenzungen/operatoren/ebb7304335a0/CheckNonlinear.lean](../../eigen/ssz/ergaenzungen/operatoren/ebb7304335a0/CheckNonlinear.lean)
- Herkunft im Arbeitsbestand: `physics/mathverify-round3.9ts40r61/ssz-nonlinear/CheckNonlinear.lean`; Zuordnung: SSZ-Ergänzung: operatoren.
- SHA-256: `ebb7304335a007dd904fc6686d7ff1137211ce42a6d4a8a6085dbdfeec7f83e4`; Arbeitsstand (mtime, UTC): `2026-11-24T11:14:44.085559+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `SSZNonlinearDecoupling`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 0 Theorem-Einträge | [`CheckNonlinear`](../../eigen/ssz/ergaenzungen/operatoren/ebb7304335a0/CheckNonlinear.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-Operatoren__CheckNonlinear.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-Operatoren__CheckNonlinear.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `<anonym:5>` · example

[Original, Zeile 5](../../eigen/ssz/ergaenzungen/operatoren/ebb7304335a0/CheckNonlinear.lean#L5). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example (b : ℝ) : deriv (coupling b) 0 = 0 ∧ deriv (deriv (coupling b)) 0 = 2*b
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `<anonym:7>` · example

[Original, Zeile 7](../../eigen/ssz/ergaenzungen/operatoren/ebb7304335a0/CheckNonlinear.lean#L7). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : deriv (coupling 1) 0 = 0 ∧ coupling 1 1 ≠ coupling 1 0
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
