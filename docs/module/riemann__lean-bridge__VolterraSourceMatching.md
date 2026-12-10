# VolterraSourceMatching.lean

- Quelle: [eigen/riemann/lean-bridge/VolterraSourceMatching.lean](../../eigen/riemann/lean-bridge/VolterraSourceMatching.lean)
- Herkunft im Arbeitsbestand: `physics/clones/Riemann-Zeta-Zero-Finding-Suite/docs/LEAN_BRIDGE/VolterraSourceMatching.lean`; Zuordnung: RH: Brücke zum Forschungsrepo.
- SHA-256: `6f920e97566627f2e7c298eefe20078aa3f7e39c7f566ce52220d213c46769c0`; Arbeitsstand (mtime, UTC): `2026-11-23T21:10:46+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `VolterraCore`, `VolterraSourceControl`
- Namespace-Zeilen: `VolterraSourceControl`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 1 Theorem-Einträge | [`VolterraSourceMatching`](../../eigen/riemann/lean-bridge/VolterraSourceMatching.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-LeanBruecke__VolterraSourceMatching.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-LeanBruecke__VolterraSourceMatching.json) |

## Fachliche Einordnung

Transportiert die vorausgesetzte Quellidentität zu übereinstimmenden Zuständen an einer hypothetischen Off-Axis-Nullstelle. Ein konditionaler Satz, der die Nullstelle nicht selbst ausschließt.

## Einzelaussagen

### `matched_at_off_axis_zero` · theorem

[Original, Zeile 10](../../eigen/riemann/lean-bridge/VolterraSourceMatching.lean#L10). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem matched_at_off_axis_zero (x : ℝ) :
    volterraUminus (fun y => (source y : ℂ)) ((Real.pi : ℂ) + I/4) x =
      volterraUplus (fun y => (source y : ℂ)) ((Real.pi : ℂ) + I/4) x
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
