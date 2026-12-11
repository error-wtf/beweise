# CheckP0.lean

- Quelle: [eigen/ssz/ergaenzungen/profile-qnm/d0c16cefe4e3/CheckP0.lean](../../eigen/ssz/ergaenzungen/profile-qnm/d0c16cefe4e3/CheckP0.lean)
- Herkunft im Arbeitsbestand: `physics/mathverify-round4.cefid_wl/ssz/CheckP0.lean`; Zuordnung: SSZ-Ergänzung: profile-qnm.
- SHA-256: `d0c16cefe4e3f1da8481c82e4d662905ec981f36087cb55f9b1ddd3f93137f71`; Arbeitsstand (mtime, UTC): `2026-11-24T11:42:21.174872+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `SSZP0ExactIsotropic`, `SSZP0CircularOrbits`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 0 Theorem-Einträge | [`CheckP0`](../../eigen/ssz/ergaenzungen/profile-qnm/d0c16cefe4e3/CheckP0.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-ProfilQNM__CheckP0.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-ProfilQNM__CheckP0.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `<anonym:6>` · example

[Original, Zeile 6](../../eigen/ssz/ergaenzungen/profile-qnm/d0c16cefe4e3/CheckP0.lean#L6). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example (l r : ℝ) (hr : 0 < r) :
    HasDerivAt (radius l) (Real.exp (-l/r) * (1+l/r)) r
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `<anonym:10>` · example

[Original, Zeile 10](../../eigen/ssz/ergaenzungen/profile-qnm/d0c16cefe4e3/CheckP0.lean#L10). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example (l r : ℝ) (hl : 0 < l) (hr : 0 < r) :
    r * deriv (lapse l) r ≠ 2 * lapse l r
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
