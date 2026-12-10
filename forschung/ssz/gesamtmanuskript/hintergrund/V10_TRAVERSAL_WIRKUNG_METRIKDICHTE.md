# V10 — Diskrete Traversal-Wirkung, hyperbolischer Grenzfall und Metrikdichte

9. Dezember 2026. **Analytisches Dossier; Lean-Quellen nicht kernelverifiziert.**
Erweiterung von V9, nicht Ersatz. Eingefügter Ausgangstext unverändert unter
`reference/V10_quellen/Traversal_Wirkungsdichte.txt`. Die Notation a,b hier
bezeichnet positive Koeffizienten der skalaren Wirkung, nicht den logarithmischen
Lapse bzw. Drift aus V9. x^0=ct, bei der Gitterdynamik t in Zeiteinheiten.

## 1. Bidirektionale tetraedrische Traversal

n_j=(±1,±1,±1)/sqrt(3), Vorzeichenprodukt +1, j=1,...,4.
Summe n_j=0, (1/4) sum n_j n_j^T=I/3. Wir wählen ein translationsinvariantes
Gitter, das die vier Verschiebungen h n_j und ihre Negativen enthält
(z.B. das von h n_1,h n_2,h n_3 erzeugte Gitter, n_4=−n_1−n_2−n_3).
Dies sind vier unorientierte Achsen bzw. acht gerichtete Schritte;
die Umkehrschritte sind eine **neue Modellannahme**, keine Herleitung aus
vier Wellenphasen.

    L_h f = 3/(4h²) sum_j [f(x+h n_j)+f(x−h n_j)−2 f(x)].

Taylor entlang jeder Achse, mit gleichmäßig beschränkten vierten Ableitungen
auf den betrachteten Segmenten, gibt L_h f=Δ f+O(h²); konkret ist der
Betrag des Fehlers höchstens h²/4 * max_j sup |(n_j·∇)^4 f|.
Für C^6 folgt der führende Term h²/16 sum_j (n_j·∇)^4 f mit O(h^4).
Für C^8:

    L_h = Δ + (h²/4) M_4(∇) + (h⁴/120) M_6(∇) + O(h⁶),
    M_k(z) = (1/4) sum_j (n_j·z)^k.

Die Schreibweise bezeichnet konstante Differentialoperatoren bzw. ihre
Polynome, nicht die Anwendung einer nichtlinearen Funktion auf f.
Für z=(x,y,z_3), S=x²+y²+z_3²,
    M_4 = [3 S²−2(x⁴+y⁴+z_3⁴)]/9.
Die Fourierdarstellung mit reellem k liefert −L_h das Symbol

    Λ_h(k) = (3/(2h²)) sum_j [1−cos(h k·n_j)]
           = |k|²−(h²/4)M_4(k)+(h⁴/120)M_6(k)+O(h⁶|k|⁸).

Insbesondere 0≤Λ_h≤12/h². Die Obergrenze ist scharf: k=(sqrt(3)π/h,0,0)
liefert alle Phasen ±π. Auf dem periodischen Gitter muss der betreffende
Modus zugelassen sein (z.B. gerade Seitenlängen in primitiven Koordinaten).

V7-Mittelung über fünf Dodekaeder-Tetraeder (arithmetisches Mittel der
Operatoren, nicht Produkt ihrer Zeitschritte) ergibt M_4=|k|⁴/5 und damit
−h²|k|⁴/20 als erste Korrektur von Λ_h. Das sechste Moment bleibt
anisotrop. Haar-Mittelung der Symbole ergibt exakt

    Λ_H(k)=6/h² [1−sin(h|k|)/(h|k|)]

mit stetiger Fortsetzung bei k=0. Entwicklung:
|k|²−h²|k|⁴/20+h⁴|k|⁶/840+O(h⁶|k|⁸).
Ein kontinuierliches Mittel über Rotationen ist im Allgemeinen ein
nichtlokaler Kugelmitteloperator, kein endlicher Gitterstencil. Ein zeitlich
wechselnder Stencil hat nicht automatisch dieselbe Dynamik wie sein Mittel:
Kommutatoren, Korrelationen und die gemeinsame Skalierung sind offen.
Auch bei exakter räumlicher Isotropie bleibt endliches h dispersiv.

## 2. Reversible Wellenregel und exakte Stabilitätsgrenze

Für konstante a,b>0 setzen wir v_c=c sqrt(b/a). Die diskrete Zeitentwicklung
wird **gewählt**, nicht aus der Rotations-Markov-Kette abgeleitet:

    u^{n+1}−2u^n+u^{n−1}=v_c² Δt² L_h u^n.

Sie ist reversibel als Zweischritt-Update (u^n,u^{n−1})↔(u^{n+1},u^n).
Pro Fouriermodus gilt z_{n+1}=2q z_n−z_{n−1}, q=1−v_c² Δt² Λ_h/2.
Für komplexe Moden gilt die reelle Erhaltungsgröße

    I=|z_{n+1}|²+|z_n|²−2q Re(z_{n+1} conjugate(z_n))
     =|z_{n+1}−q z_n|²+(1−q²)|z_n|².

Für |q|<1 ist I positiv definit, die Eigenwerte sind konjugierte
Einheitswurzeln. Für |q|>1 wächst eine Lösung exponentiell.
Bei q=±1 liegen Doppelwurzeln vor; generisch (±1)^n(C+nD).
Damit ist die strikte Stabilitätsbedingung für alle nichtnulligen Moden

    v_c Δt/h < 1/sqrt(3).

Der Nullmodus bleibt ein freier linearer Zeitmodus; Energie kontrolliert
dessen Geschwindigkeit, nicht die konstante Verschiebung. Am CFL-Endpunkt
ist der schärfste Gittermodus (sofern zugelassen) nicht allgemein
potenzbeschränkt. Es handelt sich nicht um Stabilität beliebiger nichtlinearer
SSZ-Felder.

Exakte Dispersionsrelation:

    sin²(ω Δt/2)=(v_c² Δt²/4) Λ_h(k).

Für festes k, h,Δt→0: ω²→v_c² |k|² auf dem niederfrequenten Zweig.
Dies ist eine Konsistenz-/Modenrechnung, kein allgemeiner Konvergenzsatz
mit variablen Koeffizienten. Der diskrete Abhängigkeitsbereich wächst
höchstens um h je Zeitschritt, ist polyedrisch und entspricht nicht
notwendig dem effektiven Lorentz-Kegel. Die Rotationsdiffusion aus V8
ist separat und parabolisch; sie ersetzt keine Wellengleichung.

## 3. Variable Koeffizienten aus einer diskreten Wirkung

Auf einem periodischen tetraedrischen Gitter oder für kompakt getragene
Variationen wähle a_x>0 und symmetrische positive Kantenkoeffizienten
b_{xy}=b_{yx}. Für glattes b(x) ist die Mittelpunktswahl
b_{x,x±hn_j}=b(x±hn_j/2) ein konsistentes Beispiel. Mit innerem Produkt
<.,.> einschließlich des konstanten Zellvolumens definiere

    (K_h u)_x = 3/(4h²) sum_{j,±} b_{x,x±hn_j}(u_x−u_{x±hn_j}).

Summation über ungerichtete Kanten einmalig ergibt

    <u,K_h u> = 3/(4h²) sum_{Kanten xy} b_xy |u_x−u_y|² * Zellvolumen ≥0.

K_h ist symmetrisch. Taylor der beiden Kanten in jeder Richtung liefert
K_h u=−div(b∇u)+O(h²) bei hinreichend glatten Koeffizienten und u.
Denn das Richtungs-Paar liefert −h²[b D_j² u+(D_j b)D_j u]+O(h⁴).
Die quadratische Zeitwirkung, in x^0 statt t, lautet

    S_h= (1/2) ∫ dx^0 [<∂_0 u,a ∂_0 u>−<u,K_h u>].

Ihre Variation ergibt a ∂_0²u+K_h u=0 für zeitunabhängiges a.
Die räumliche Kontinuumswirkung (bei der Zellvolumen-Riemannsumme)
ist S=1/2 ∫ [a (∂_0 u)²−b |∇u|²] d^4x.
Für zeitabhängiges a lautet der zeitliche Term ∂_0(a∂_0 u);
Energieerhaltung gilt im Allgemeinen nur bei zeitunabhängigen Koeffizienten.

Für feste a,b ist der vollständig diskrete Schritt
    a (u^{n+1}−2u^n+u^{n−1})/δ² +K_h u^n=0,
δ=c Δt. Er folgt auch aus der diskreten quadratischen Wirkung mit
zeitlichen Kanten und räumlichem Potential auf den Zeitschichten.
Setze v=(u^{n+1}−u^n)/δ und m=(u^{n+1}+u^n)/2. Die exakte Invariante

    E_{n+1/2}=1/2 <v,a v>+1/2 <u^{n+1},K_h u^n>
             =1/2 <v,(a−δ² K_h/4)v>+1/2 <m,K_h m>

folgt durch Multiplikation der Rekurrenz mit u^{n+1}−u^{n−1}.
Hier sind a,K_h zeitunabhängig. Auf einem endlichen periodischen Gitter
ist die Invariante koerziv modulo dem konstanten Raumverschiebungsmodus,
wenn δ² λ_max(a^−1/2 K_h a^−1/2)<4.
Die Kantenabschätzung |u_x−u_y|²≤2(|u_x|²+|u_y|²) ergibt

    λ_max ≤ 12 b_max/(a_min h²).

Somit genügt c Δt/h sqrt(b_max/a_min)<1/sqrt(3).
Das ist ein expliziter konservativer Stabilitätstest für räumlich
veränderliche Koeffizienten. Eine vollständige Konvergenz in Sobolev-Normen,
homogenisierte Orientierungskopplung sowie die korrekte Gitter-/Zeitwahl
bleiben separate Verpflichtungen.

## 4. Rekonstruktion aus der Wirkungsdichte statt nur aus dem Kegel

Euler-Lagrange: −∂_0(a∂_0φ)+∂_i(b∂_iφ)=0 (das negative des
gleichwertigen Variationsoperators). Symbol H^{μν}ξ_μ ξ_ν mit
H=diag(−a,b,b,b); H wird als kontravariante Tensordichte vom Gewicht +1
interpretiert. Das ist eine zusätzliche Kovarianzannahme.

Für die statische isotrope Metrik g=diag(−A²,B,B,B), A,B>0:

    sqrt(−det g)=A B^(3/2),
    H=sqrt(−det g) g^−1,
    a=B^(3/2)/A, b=A sqrt(B).

Daraus exakt und eindeutig in der positiven Klasse:

    B=sqrt(ab), A=(b³/a)^(1/4),
    g_00=−sqrt(b³/a), g_ij=sqrt(ab) δ_ij.

Der Charakteristikkegel bestimmt nur b/a=A²/B.
Der vollständige (absolut normierte) kinetische Dichtekoeffizient
fixiert zusätzlich die konforme Skalierung. Dies gilt allgemein in
vier Dimensionen: für symmetrisches invertierbares H mit Signatur (−+++)

    det H = det g < 0,
    g = sqrt(−det H) H^−1.

Beweis: det(sqrt(−det g) g^−1)=(−det g)^2/det g=det g.
Rückrichtung: det g=(−det H)^2/det H=det H, dann ergibt sich
sqrt(−det g)g^−1=H. Signatur bleibt nach positiver Multiplikation
und Inversion erhalten. Dichte-Transformationsgesetz ist notwendig,
damit dies unter Koordinatenwechseln eine Metrik ist.

Falls tatsächlich H=Z(x) sqrt(−det g)g^−1 mit unbekanntem Z>0,
liefert die Rekonstruktion g_rec=Z g (in 4D), nicht g.
Die Transformation H→ZH lässt Kegel unverändert, aber bei variablem Z
entsteht im vollständigen Divergenzoperator ein zusätzlicher Term
(∂_μ Z)H^{μν}∂_νφ. Eine konstante Normierung ist aus der homogenen
Wellengleichung allein ebenfalls nicht beobachtbar. Eine physikalische
Kalibrierung/Kopplungsnormierung ist daher unverzichtbar.

## 5. Segmentierung und dynamische Krümmung

Bei Identifikation der äußeren Uhrenrate mit A:

    1+Xi_out = (a/b³)^(1/4).
    v_lok=√B v/A,  1+Xi_in=1/√(1−v_lok²/c²),
    D=A/γ_lok.

Für Xi_out≥0 wäre a≥b³ erforderlich; positive a,b allein erzwingen das
nicht. Die innere Segmentierung ist keine Metrikkomponente.
Die V9-Krümmungsformeln gelten für a_log=log A=(3 log b−log a)/4,
b_log=(log B)/2=(log a+log b)/4. Insbesondere

    R_0i0j=A Hess_h(A)_ij
          =2 Xi_i Xi_j/(1+Xi)^4 − Hess_h(Xi)_ij/(1+Xi)^3,
    h=B I, R_ijkl^(4)=R_ijkl^(h).

Hier R_{0i0j} mit x^0=ct und der V9-Krümmungskonvention, statisch,
kein Shift. Für B=1:
    G_00=0, G_ij=(δ_ij Δ A−A_ij)/A.
Einstein-Vakuum verlangt Δ A=0 (Spur) und A_ij=0; dann lokal flach.
Die Formel liefert keine gravitative Dynamik und kein Experiment.

## 6. Neue Rückwärtsprüfung: Welche Traversaldichte würde ART verlangen?

In isotropen Koordinaten mit U=GM/(rc²) und schwachem Feld:
    a=1+a1 U+a2 U²+O(U³),
    b=1+b1 U+b2 U²+O(U³).
Aus g_00=−1+2U−2β_PPN U²+..., B=1+2γ_PPN U+...
folgt in erster Ordnung
    a1−3b1=4, a1+b1=4γ_PPN,
    a1=1+3γ_PPN, b1=γ_PPN−1.
Bei γ_PPN=1 gilt a1=4,b1=0 und in zweiter Ordnung
    a2−3b2=12−4β_PPN.
Insbesondere für β_PPN=1: a2−3b2=8.

Exakt für das isotrope Schwarzschild-Außenfeld (U<2):
    A=(1−U/2)/(1+U/2), B=(1+U/2)^4,
    a=(1+U/2)^7/(1−U/2), b=1−U²/4.
Somit a=1+4U+(29/4)U²+..., b=1−U²/4.
Für den früheren exponentiellen Kandidaten A=e^(−U), B=e^(2U)
gilt dagegen a=e^(4U), b=1. Beide erfüllen dieselben β,γ bis zur
genannten Ordnung, sind aber nicht identisch. V9 zeigt die Nicht-Ricci-
Flachheit des exponentiellen Kandidaten. Diese Rückwärtsrechnung ist
ein Zieltest, keine Herleitung der Schwarzschild-Metrik aus SSZ.
U ist die isotrope Koordinatenvariable; keine Aussage über den Horizont.

## 7. Offene fundamentale Verpflichtungen

- unabhängige mikroskopische Auswahl der hyperbolischen, reversiblen
  Traversal (nicht aus Diffusion oder Isotropie allein);
- physikalische Bestimmung von a,b samt absoluter Normierung und Kopplung;
- Homogenisierung zeit-/ortsabhängiger tetraedrischer Orientierung;
- universeller Lorentz-Kegel aller Materiefelder, lokale Boost-Symmetrie;
- Rückkopplung Materie → a,b bzw. allgemein H und tensorielle
  gravitative Feldgleichungen, Erhaltungssätze, Newton-/PPN-/Wellentests;
- formale Kontinuumslimites, Tensor-/Dichtetransformation und Spektralanalyse;
- acht ursprüngliche Hauptverpflichtungen und FinitePlateauTarget
  bleiben offen im Lean-Kernel.

SSZ-MET-001 bis 012 aus dem Eingangstext sind im Dossier adressiert.
001/002 analytische Stencil-Konsistenz, 003–007 bedingte Rekonstruktion,
008/009 statische Geometrie, 010 Dichteskalierung, 011/012 offen als
fundamentale Physik. Die neue Lean-Datei enthält nur algebraische
Beweisglieder. Keine Behauptung, SSZ sei damit vollständig bewiesen.
