# KernelIndependenceFixture.lean

- Quelle: [eigen/ssz/ergaenzungen/pruefquellen/6eb6796203e3/KernelIndependenceFixture.lean](../../eigen/ssz/ergaenzungen/pruefquellen/6eb6796203e3/KernelIndependenceFixture.lean)
- Herkunft im Arbeitsbestand: `beweise/VERIFICATION_INFRASTRUCTURE/evidence/hier-ssz-independent.1bfNr3Km/verify-bxud8aks/nanoda-ml4f4g0_/KernelIndependenceFixture.lean`; Zuordnung: SSZ-Ergänzung: pruefquellen.
- SHA-256: `6eb6796203e3d1f3459b1576a36946ac24c2d6695d76d3dfbd5dec76049ac6e4`; Arbeitsstand (mtime, UTC): `nicht belegt`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: keine expliziten Treffer; Lean kann implizit `Init` laden.
- Namespace-Zeilen: `KernelIndependenceFixture`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `KONTROLLE_BESTANDEN`; 2 Theorem-Einträge | [`fassungen.f6eb6796203e3.KernelIndependenceFixture`](../../eigen/ssz/ergaenzungen/pruefquellen/6eb6796203e3/KernelIndependenceFixture.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-Pruefquellen__6eb6796203e3_KernelIndependenceFixture.compile.log) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `publicIdentity` · theorem

[Original, Zeile 3](../../eigen/ssz/ergaenzungen/pruefquellen/6eb6796203e3/KernelIndependenceFixture.lean#L3). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem publicIdentity (n : Nat) : n + 0 = n
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `contamination` · axiom

[Original, Zeile 5](../../eigen/ssz/ergaenzungen/pruefquellen/6eb6796203e3/KernelIndependenceFixture.lean#L5). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
axiom contamination : False
```

Postulat, kein erbrachter Beweis.

### `tainted` · theorem

[Original, Zeile 7](../../eigen/ssz/ergaenzungen/pruefquellen/6eb6796203e3/KernelIndependenceFixture.lean#L7). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem tainted (n : Nat) : n + 0 = n
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
