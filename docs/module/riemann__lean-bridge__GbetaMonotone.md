# GbetaMonotone.lean

- Quelle: [eigen/riemann/lean-bridge/GbetaMonotone.lean](../../eigen/riemann/lean-bridge/GbetaMonotone.lean)
- Herkunft im Arbeitsbestand: `physics/clones/Riemann-Zeta-Zero-Finding-Suite/docs/LEAN_BRIDGE/GbetaMonotone.lean`; Zuordnung: RH: Brücke zum Forschungsrepo.
- SHA-256: `10a1fd1bd862b4d71fbb8d5a8fa4227d3e1733af8bdc72cd26372fcc8e16bdb7`; Arbeitsstand (mtime, UTC): `2026-11-23T14:38:04+00:00`.
- Git-Metadaten für die exakten Bytes: `e5dfc7b67735138392484e5afe462f0ccd251a12`; `root` am `2026-11-23T15:38:04+01:00`.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: keine expliziten Treffer.
- [Quellblob am identischen Git-Commit](https://github.com/error-wtf/Riemann-Zeta-Zero-Finding-Suite/blob/e5dfc7b67735138392484e5afe462f0ccd251a12/docs/LEAN_BRIDGE/GbetaMonotone.lean)

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 2 Theorem-Einträge | [`Mathverify.GbetaMonotone`](../../projekte/mathverify/Mathverify/GbetaMonotone.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/Mathverify__Mathverify_GbetaMonotone.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/Mathverify__Mathverify_GbetaMonotone.json) |
| Mathverify-Replay 03.12. | `BUILT_AND_AUDITED`; 2 Theorem-Einträge | [`Mathverify.GbetaMonotone`](../../projekte/mathverify/Mathverify/GbetaMonotone.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.GbetaMonotone.build.log) · [Theorem-Typen](../../evidence/mathverify-20261203/declarations/Mathverify.GbetaMonotone.json) |

## Fachliche Einordnung

Vergleicht die korrigierte Größe mit einer unteren Vergleichsgröße. Positivität fließt nur in der bewiesenen Ungleichungsrichtung vom kleineren zum größeren Ausdruck; Vereinbarkeit mit den normierten Eingaben bleibt zu prüfen.

## Einzelaussagen

### `G_korr_identity` · theorem

[Original, Zeile 18](../../eigen/riemann/lean-bridge/GbetaMonotone.lean#L18). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem G_korr_identity (T β P kk kk' : ℝ) :
    (1 + kk) * (T - 2 * β) + kk' - P * kk ^ 2 / (2 * β)
      = (1 + kk) * (T - 4 * β) + kk' - P * kk ^ 2 / (2 * β) + 2 * β * (1 + kk)
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten).

### `G_korr_positive` · theorem

[Original, Zeile 25](../../eigen/riemann/lean-bridge/GbetaMonotone.lean#L25). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem G_korr_positive {T β P kk kk' : ℝ} (hβ : 0 < β) (hkk : -1 < kk)
    (hpos : 0 < (1 + kk) * (T - 4 * β) + kk' - P * kk ^ 2 / (2 * β)) :
    0 < (1 + kk) * (T - 2 * β) + kk' - P * kk ^ 2 / (2 * β)
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
