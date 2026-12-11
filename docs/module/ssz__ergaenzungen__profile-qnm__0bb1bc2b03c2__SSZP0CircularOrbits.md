# SSZP0CircularOrbits.lean

- Quelle: [eigen/ssz/ergaenzungen/profile-qnm/0bb1bc2b03c2/SSZP0CircularOrbits.lean](../../eigen/ssz/ergaenzungen/profile-qnm/0bb1bc2b03c2/SSZP0CircularOrbits.lean)
- Herkunft im Arbeitsbestand: `physics/mathverify-round4.cefid_wl/ssz/SSZP0CircularOrbits.lean`; Zuordnung: SSZ-Ergänzung: profile-qnm.
- SHA-256: `0bb1bc2b03c22873b242414135007892e10eaab3b0594e3a96bd4831b619d62d`; Arbeitsstand (mtime, UTC): `2026-11-24T11:42:43.727582+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `SSZP0CircularOrbits`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 18 Theorem-Einträge | [`SSZP0CircularOrbits`](../../eigen/ssz/ergaenzungen/profile-qnm/0bb1bc2b03c2/SSZP0CircularOrbits.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-ProfilQNM__SSZP0CircularOrbits.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-ProfilQNM__SSZP0CircularOrbits.json) |

## Fachliche Einordnung

Untersucht Kreisbahnen, Photonenradius und ausgewählte Stabilitätsbedingungen für das fixierte P0-Profil. Der Ausschluss einer positiven Photonensphäre gilt nicht für Profile, die bloß denselben Namen tragen.

## Einzelaussagen

### `hden` · theorem

[Original, Zeile 10](../../eigen/ssz/ergaenzungen/profile-qnm/0bb1bc2b03c2/SSZP0CircularOrbits.lean#L10). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem hden {l r : ℝ} (hl : 0 < l) (hr : 0 < r) : (r+l)^2 ≠ 0
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `potential_derivative` · theorem

[Original, Zeile 13](../../eigen/ssz/ergaenzungen/profile-qnm/0bb1bc2b03c2/SSZP0CircularOrbits.lean#L13). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem potential_derivative (l L r : ℝ) (hs : r+l ≠ 0) :
    HasDerivAt (potential l L) (2*(r*l-L^2)/(r+l)^3) r
```

Im Beweisskript sichtbar: `convert` (stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele); `rfl` (nutzt definitorische Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten).

### `p0_no_positive_photon_sphere` · theorem

[Original, Zeile 22](../../eigen/ssz/ergaenzungen/profile-qnm/0bb1bc2b03c2/SSZP0CircularOrbits.lean#L22). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem p0_no_positive_photon_sphere (l r : ℝ) (hl : 0 < l) (hr : 0 < r) :
    r * deriv (lapse l) r ≠ 2 * lapse l r
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `decide` (wertet eine entscheidbare Proposition aus); `rw` (schreibt mit angegebenen Gleichheiten um); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `nlinarith` (verknüpft auch nichtlineare algebraische Fakten).

### `p0_null_potential_derivative` · theorem

[Original, Zeile 36](../../eigen/ssz/ergaenzungen/profile-qnm/0bb1bc2b03c2/SSZP0CircularOrbits.lean#L36). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem p0_null_potential_derivative (l L r : ℝ) (hl : 0 < l) (hr : 0 < r) :
    HasDerivAt (nullPotential l L) (-2*L^2/(r+l)^3) r
```

Im Beweisskript sichtbar: `convert` (stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele); `rfl` (nutzt definitorische Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

### `circular_orbit_angular_momentum` · theorem

[Original, Zeile 44](../../eigen/ssz/ergaenzungen/profile-qnm/0bb1bc2b03c2/SSZP0CircularOrbits.lean#L44). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem circular_orbit_angular_momentum (l L r : ℝ) (hl : 0 < l) (hr : 0 < r) :
    deriv (potential l L) r = 0 ↔ L^2 = r*l
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `decide` (wertet eine entscheidbare Proposition aus); `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `circular_orbit_energy` · theorem

[Original, Zeile 50](../../eigen/ssz/ergaenzungen/profile-qnm/0bb1bc2b03c2/SSZP0CircularOrbits.lean#L50). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem circular_orbit_energy (l L r : ℝ) (hl : 0 < l) (hr : 0 < r) (h : L^2 = r*l) :
    potential l L r = r/(r+l)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

### `circular_orbit_stability` · theorem

[Original, Zeile 57](../../eigen/ssz/ergaenzungen/profile-qnm/0bb1bc2b03c2/SSZP0CircularOrbits.lean#L57). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem circular_orbit_stability (l L r x : ℝ) (hl : 0 < l) (hr : 0 < r) (hx : 0 < x)
    (h : L^2 = r*l) :
    potential l L x - potential l L r = l*(x-r)^2/((x+l)^2*(r+l))
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten).

### `coordinate_time_antiderivative` · theorem

[Original, Zeile 63](../../eigen/ssz/ergaenzungen/profile-qnm/0bb1bc2b03c2/SSZP0CircularOrbits.lean#L63). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem coordinate_time_antiderivative (l r : ℝ) (hr : 0 < r) :
    HasDerivAt (flightPrimitive l) ((1+l/r)^2) r
```

Im Beweisskript sichtbar: `convert` (stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele); `rfl` (nutzt definitorische Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
