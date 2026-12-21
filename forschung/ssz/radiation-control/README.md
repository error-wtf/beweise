# WST–SSZ Relational Radiation Control

> **Theoretischer Forschungsentwurf, 21.12.2026.** Direkt aus den Nutzernachrichten übernommen. Keine Autorenfreigabe, kein Lean-Nachweis dieses neuen Programms und kein Nachweis eines SSZ-basierten Verfahrens zur Neutralisierung ionisierender Strahlung.
>
> **Sicherheit:** Nur ungefährliche optische Referenzmodelle und synthetische Daten. Keine praktischen Versuche mit radioaktiven Quellen oder ionisierender Strahlung außerhalb qualifizierter Einrichtungen. Diese Dokumentation ist keine Experimentieranleitung.

## 1. Frage und begriffliche Trennung

Untersucht werden soll, unter welchen mathematischen und physikalischen Voraussetzungen die schädliche Wirkung von Strahlung durch veränderte Phasenrelationen, Modenverteilungen, Resonanzbedingungen, Materialantwort und Energieübertragung reduziert werden kann.

Fünf Ebenen dürfen nicht verwechselt werden:

1. **Abschirmung:** Die Strahlung erreicht das geschützte Objekt nicht.
2. **Phasen-/Modenkontrolle:** Die räumliche oder modale Verteilung ändert sich.
3. **Energietransformation:** Energie wird auf andere Freiheitsgrade übertragen.
4. **Emissionskontrolle:** Die Bedingungen der Entstehung ändern sich.
5. **Materiestabilisierung:** Die intrinsische Dynamik der Quelle ändert sich.

Eine abgeschirmte radioaktive Quelle bleibt radioaktiv. Lokale Feldauslöschung ist keine Energievernichtung. Eine veränderte Beobachterzeit ist keine intrinsische Stabilisierung.

## 2. Mathematische Referenzmodelle

Für ein Gesamtsystem \(\mathcal H_{\mathrm{tot}}=\mathcal H_R\otimes\mathcal H_M\) wird

\[
H_{\mathrm{tot}}=H_R+H_M+H_{\mathrm{int}}
]

angesetzt. Ein etwaiger SSZ-Beitrag \(\Delta H_{\mathrm{seg}}\) müsste unabhängig hergeleitet werden und im Referenzgrenzfall verschwinden. Er darf nicht nachträglich so gewählt werden, dass ein erwünschtes Ergebnis entsteht.

Folgende algebraische Referenzsätze sind als **Formalisierungsziele** formuliert, nicht als durch dieses Dokument verifiziert:

- **Unitäres No-Go:** \(U^\dagger U=I\) und \(U\psi=0\) implizieren \(\psi=0\). Ein unitärer Operator vernichtet keinen von null verschiedenen Gesamtzustand.
- **Lokale Unterdrückung:** Für einen Projektor \(P\) kann \(PU\psi=0\) bei \(U\psi\ne0\) gelten. Das betrifft nur den geschützten Modenraum.
- **Kohärenzgrenze:** Für zwei Moden ist
  \[
  I_{\min}=I_1+I_2-2|\gamma_{12}|\sqrt{I_1I_2}.
  \]
  Vollständige mittlere Auslöschung verlangt im Modell volle Kohärenz und gleiche Intensitäten.
- **Isotrope inkohärente Moden:** \(C=(I_{\mathrm{tot}}/N)I_N\) bleibt unter unitärer Mischung innerhalb desselben vollen Modenraums invariant.
- **Passive Streuung:** Aus \(S^\dagger S\preceq I\) folgt \(A_{\mathrm{abs}}=I-S^\dagger S\succeq0\). Mit einem Transferoperator gilt im erweiterten Bilanzmodell \(S^\dagger S+L^\dagger L=I\).
- **Vierphasenselektion:** Ein \(2\pi\)-periodisches Profil mit \(K(\theta+\pi/2)=K(\theta)\) besitzt nur Fourier-Indizes \(n\in4\mathbb Z\). Ob diese Symmetrie physikalisch realisiert ist, bleibt offen.

## 3. Energie, Kausalität und Passivität

Die elektromagnetische Referenzbilanz ist der Poynting-Satz

\[
\frac{\partial u_{\mathrm{EM}}}{\partial t}+\nabla\cdot\mathbf S=-\mathbf J\cdot\mathbf E.
\]

Eine Abnahme eines Strahlungsmodus muss als Energiefluss oder Energieübertragung bilanziert werden. Für eine kausale Materialantwort wird

\[
\mathbf J(t)=\int_{-\infty}^{t}K(t,s)\mathbf E(s)\,ds,\qquad K(t,s)=0\ \text{für }s>t
\]

angesetzt. Passivität, Stabilität und die positiv semidefinite dissipative Antwort im Frequenzraum sind verbindliche Bedingungen. Ein beliebiger SSZ-Korrekturkern ist ohne diese Nachweise nicht zulässig.

Die etablierten Phänomene kohärente perfekte Absorption und Purcell-Effekt zeigen begrenzte Kontrollmöglichkeiten in geeigneten Systemen. Sie beweisen weder eine universelle Gegenphasenmethode noch die Kontrollierbarkeit beliebiger Kernzerfälle.

## 4. Zerfalls-No-Go unter bloßer Uhrenratenskalierung

Bei intrinsischer Rate \(\lambda_0\) bezüglich der Eigenzeit und \(d\tau/dt=D(t)\) gilt im einfachen exponentiellen Referenzmodell

\[
\boxed{N(t)=N_0\exp\left(-\lambda_0\int_0^tD(s)\,ds\right)}.
\]

Die intrinsische Rate bezüglich \(\tau\) bleibt unverändert. Für konstantes \(D\) wird die beobachtete Halbwertszeit \(T_{1/2}^{\mathrm{obs}}=T_{1/2}^{\mathrm{proper}}/D\). Ist zusätzlich

\[
\int_0^\infty D(s)\,ds=\infty,\qquad \lambda_0>0,
\]

dann folgt weiterhin \(N(t)\to0\). Reine Zeitumskalierung neutralisiert die Quelle also nicht.

Ein dimensionsloser Vergleich mit einer lokalen Referenzfrequenz \(\nu\) liefert im selben Skalierungsmodell

\[
\boxed{\frac{\lambda_{\mathrm{obs}}}{\nu_{\mathrm{obs}}}
=\frac{D\lambda_0}{D\nu_0}=\frac{\lambda_0}{\nu_0}}.
\]

Eine tatsächlich gemessene Änderung dieses Verhältnisses könnte durch gemeinsame Uhrenratenskalierung allein nicht erklärt werden; andere physikalische Einflüsse müssten dann getrennt untersucht werden.

## 5. Verbindung zum vorhandenen Repository

- [V23 `IntrinsicPhaseBinding`](../phasemodelle/v23/IntrinsicPhaseBinding.lean): algebraische Untergrenzen in einem Vergleichspotential, keine Kernphysik.
- [V24 `DiscretePhaseResonance`](../phasemodelle/v24/DiscretePhaseResonance.lean): Vierphasen-Algebra, noch keine nachgewiesene Strahlungswirkung.
- [Carmen-Core](../carmen-core/README.md) und [Traversal-Uhr](../traversal-uhr/README.md): relationale Phasen-, Frequenz- und Traversalbausteine.
- [V25-Laufzeiten und Streuung](../../../docs/V25-Laufzeiten-und-Streuung.md): inverse Geometrie und ausdrücklicher Hinweis, dass daraus keine Strahlungsneutralisierung folgt.
- [WST–SSZ inverse scattering](../wst-ssz-inverse-scattering/README.md): gemeinsames relationales Forschungsprogramm.

Die Verweise übernehmen nicht automatisch den Verifikationsstatus des neuen Strahlungsprogramms.

## 6. Formales Zielregister

| ID | Ziel | Status |
|---|---|---|
| RC-001 | Unitäre Zustandsvernichtung ausgeschlossen | OFFEN für dieses Programm |
| RC-002 | Lokale Unterdrückung im geschützten Unterraum | OFFEN |
| RC-003 | Kohärenzabhängige Interferenzgrenze | OFFEN |
| RC-004 | Invarianz gleichmäßig inkohärenter Zustände | OFFEN |
| RC-005 | Positivität passiver Absorptionsoperatoren | OFFEN |
| RC-006 | Energieerhaltung im erweiterten System | OFFEN |
| RC-007 | Vierphasiges Fourier-Selektionsgesetz | OFFEN; V24 ist separater Baustein |
| RC-008 | Kausalität der Materialantwort | OFFEN |
| RC-009 | Passivität der dynamischen Kopplung | OFFEN |
| RC-010 | Untergrenzen intrinsischer Bindung | OFFEN; V23 ist separater Baustein |
| RC-011 | Zerfallsinvarianz unter Uhrenratenskalierung | OFFEN |
| RC-012 | Dimensionsloser Zerfallsratentest | OFFEN |
| RC-013 | Identifizierbarkeit inverser Kopplungsmodelle | OFFEN |
| RC-014 | Konvergenz diskreter und effektiver Observablen | OFFEN |
| RC-015 | Unabhängige SSZ-Kopplungsvorhersage | OFFEN |
| RC-016 | Ausschluss zirkulärer Parameterbestimmung | OFFEN |

## 7. Verbindliche Forschungsregeln

- Etablierte Physik, analytische Referenzmodelle, SSZ-Hypothesen und neue Vorhersagen getrennt kennzeichnen.
- Energieerhaltung, Kausalität, Passivität und Stabilität vor jeder positiven Kontrollbehauptung nachweisen.
- Nur optische und synthetische Referenzdaten verwenden; Trainings- und Validierungsdaten trennen.
- Alternative mikroskopische Modelle mit identischen Messdaten konstruieren und Nicht-Eindeutigkeit ausweisen.
- Dosis und biologische Wirkung nicht mit einer bloßen Zustandsnorm oder Feldintensität gleichsetzen; Sekundärstrahlung, Wärme, Kontrollenergie und Langzeitrisiken mitbilanzieren.
- Nukleare Stabilität bleibt eine fundamentale theoretische Frage. Eine eigenständige Herleitung der starken oder schwachen Kernwechselwirkung aus SSZ fehlt.
- Kein Eintrag wird ohne tatsächlichen Kernel-Replay und Axiom-Audit als verifiziert ausgewiesen.

Das Programm soll auch dann verwertbar bleiben, wenn einzelne SSZ-Hypothesen widerlegt werden. Ziel ist eine belastbare Theorie kontrollierter Wechselwirkungen, nicht die Bestätigung einer vorgegebenen Behauptung.
