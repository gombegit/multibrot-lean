/-
Literal periodic full marked chart: pull the actual target canonical
quad by the already aligned marked covering inverse. Its central
part is the same physical return sheet, and the exact proper middle
of the original good leaf has its full coordinate in this chart.
There is no new source rectangle chosen independently and no
assumed width-identity or injectivity outside the central trim.
-/
module
public import GeneralMultibrot.ActualDLH4ProperMiddle
public import GeneralMultibrot.CanonicalActualALAlignedCover
public import GeneralMultibrot.ActualDLExactMiddleCore

@[expose] public section
open Set Filter Topology Function Complex unitInterval MeasureTheory
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLMaximalInitialLift
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.CanonicalActualMarkedSmoothCoordinate
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.ActualDLExactMiddleCore
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2100000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- The exact pulled full physical periodic chart of the original
untrimmed canonical rectangle, using the actual selected inverse. -/
def periodicH4FullChart {ι κ:Type*}{Y':Set ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    {a:Arc P h}{b:Arc Q k}{F:ℂ→ℂ}
    (C:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    {HT:Sys Y' N' Q k}(M:MarkedFlower HT b):ℂ→ℂ:=
  P a.e∘C.R∘M.R.Φ

/-- This full physical lift has exact return commutation and an
embedded central core whenever the original physical central
rectangle is embedded. -/
theorem actual_periodic_H4_chart {ι κ:Type*}{Y Y':Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y N P h)(HT:Sys Y' N' Q k)(a:Arc P h)(b:Arc Q k){F:ℂ→ℂ}
    (C:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))(M:MarkedFlower HT b)
    {q:ℂ→ℂ}(qi:InjOn q (Bx (M.R.W-2)))
    (hBase:∀w∈Bx (M.R.W-2),q w=Q b.e (M.R.Φ (w+1))):
    DifferentiableOn ℂ (periodicH4FullChart C M) (Bx M.R.W)∧
    MapsTo (periodicH4FullChart C M) (Bx M.R.W) Y∧
    (∀w∈Bx M.R.W,F (periodicH4FullChart C M w)=Q b.e (M.R.Φ w))∧
    InjOn (periodicH4FullChart C M) (centralDomain M.R.W):=by
  have hLd:DifferentiableOn ℂ (periodicH4FullChart C M) (Bx M.R.W):=
    (HS.af _).diff.comp (C.Rd.comp M.R.q.d M.R.q.m) (C.Rm.comp M.R.q.m)
  have hLm:MapsTo (periodicH4FullChart C M) (Bx M.R.W) Y:=
    (HS.af _).maps.comp (C.Rm.comp M.R.q.m)
  have hComm:∀w∈Bx M.R.W,F (periodicH4FullChart C M w)=Q b.e (M.R.Φ w):=by
    intro w hw
    have he:=C.phys _ (C.Rm (M.R.q.m hw))
    rw [C.TR _ (M.R.q.m hw)] at he
    exact he.symm
  refine ⟨hLd,hLm,hComm,?_⟩
  intro u hu v hv he
  have hU:=central_shift_back _ hu
  have hV:=central_shift_back _ hv
  have hEq:q (u-1)=q (v-1):=by
    rw [hBase _ hU,hBase _ hV,sub_add_cancel,sub_add_cancel,
      ←hComm _ (centralDomain_sub _ hu),←hComm _ (centralDomain_sub _ hv),he]
  simpa using congrArg (fun z:ℂ=>z+1) (qi hU hV hEq)

/-- The exact actual proper middle in the source strip has smooth
full coordinates in the literal pulled original rectangle. Its
actual ideal limits are transported through the aligned two-end
cover square, without picking new physical middle coordinates. -/
theorem actual_periodic_H4_middle_coordinate {ι κ:Type*}{Y Y':Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y N P h)(HT:Sys Y' N' Q k)(a:Arc P h)(b:Arc Q k){F:ℂ→ℂ}
    (C:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    (D:MarkedCoverIso (P a.f) (Q b.f) F (h a.f) (k b.f))
    (hSq:∀z∈S (h a.e),b.T (C.T z)=D.T (a.T z))(M:MarkedFlower HT b)
    {g:ℝ→ℂ}(gd:DifferentiableOn ℝ g Ipar)
    (β:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    (hP:∀r∈Ioo (0:I) 1,P a.e (β.path r)=g r):
    ∃z:ℝ→ℂ,DifferentiableOn ℝ z Ipar∧MapsTo z Ipar (Bx M.R.W)∧
      (∀r∈Ipar,g r=periodicH4FullChart C M (z r))∧
      Tendsto z (𝓝[>] (0:ℝ)) (𝓝 (M.lower (C.b (β.path 0).re):ℂ))∧
      ∃y:ℝ,Tendsto z (𝓝[<] (1:ℝ)) (𝓝 ((M.upper y:ℂ)+Complex.I)):=by
  obtain ⟨y,ζc,ζm,ζlo,ζhi⟩:=actual_H4_proper_marked_limits HS a β
  let ζ:ℝ→ℂ:=(actualProperPath β).extend
  have hRel:∀r∈Ipar,P a.e (ζ r)=g r:=by
    intro r hr
    change P a.e ((actualProperPath β).extend r)=g r
    rw [Path.extend_apply _ ⟨hr.1.le,hr.2.le⟩]
    exact hP ⟨r,hr.1.le,hr.2.le⟩ hr
  have ζd:DifferentiableOn ℝ ζ Ipar:=actual_selected_smooth_analytic_lift
    (GeneralMultibrot.CanonicalQuadCore.isOpen_S _) (HS.af _).diff (HS.af _).deriv_ne gd ζc ζm hRel
  let u:=C.T∘ζ
  have um:MapsTo u Ipar (S (k b.e)):=C.Tm.comp ζm
  have ud:DifferentiableOn ℝ u Ipar:=(C.Td.restrictScalars ℝ).comp ζd ζm
  let z:=M.R.Ψ∘u
  have zd:DifferentiableOn ℝ z Ipar:=(M.R.q.d'.restrictScalars ℝ).comp ud um
  have zm:MapsTo z Ipar (Bx M.R.W):=M.R.q.m'.comp um
  have hEq:∀r∈Ipar,g r=periodicH4FullChart C M (z r):=by
    intro r hr
    change g r=P a.e (C.R (M.R.Φ (M.R.Ψ (u r))))
    rw [M.R.q.r _ (um hr)]
    change g r=P a.e (C.R (C.T (ζ r)))
    rw [C.RT _ (ζm hr),hRel _ hr]
  have ulo:Tendsto u (𝓝[>] (0:ℝ)) (𝓝[S (k b.e)] (C.b (β.path 0).re:ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨(C.blo _).comp ζlo,?_⟩
    exact (show ∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ipar from Ioo_mem_nhdsGT one_pos).mono um
  have zlo: Tendsto z (𝓝[>] (0:ℝ)) (𝓝 (M.lower (C.b (β.path 0).re):ℂ)):=(M.lowerLim _).comp ulo
  have hhi:Tendsto (b.T∘u) (𝓝[<] (1:ℝ)) (𝓝[S (k b.f)] (D.b y:ℂ)):=by
    have h: Tendsto (D.T∘a.T∘ζ) (𝓝[<] (1:ℝ)) (𝓝 (D.b y:ℂ)):=(D.blo _).comp ζhi
    refine tendsto_nhdsWithin_iff.mpr ⟨h.congr' ?_,?_⟩
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
      exact (hSq _ (ζm ht)).symm
    · exact (show ∀ᶠ t:ℝ in 𝓝[<] 1,t∈Ipar from Ioo_mem_nhdsLT one_pos).mono fun t ht=>b.L.m (um ht)
  have zhi:Tendsto z (𝓝[<] (1:ℝ)) (𝓝 ((M.upper (D.b y):ℂ)+Complex.I)):=by
    refine ((M.upperLim _).comp hhi).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    change M.R.Ψ (b.T' (b.T (u t)))=M.R.Ψ (u t)
    rw [b.L.l _ (um ht)]
  exact ⟨z,zd,zm,hEq,zlo,D.b y,zhi⟩

/-- Fully literal periodic H4' input for one actual smooth good
leaf, with true original retained corner and exact selected
original prefix. The source canonical chart is the actual inverse
of the original full target chart. -/
theorem actual_periodic_H4_from_proper_gap {ι κ:Type*}{Y Y':Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y N P h)(HT:Sys Y' N' Q k)(a:Arc P h)(b:Arc Q k){F:ℂ→ℂ}
    (C:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    (D:MarkedCoverIso (P a.f) (Q b.f) F (h a.f) (k b.f))
    (hSq:∀z∈S (h a.e),b.T (C.T z)=D.T (a.T z))(M:MarkedFlower HT b)
    {U:Set ℂ}(hUY:U⊆Y){g:ℝ→ℂ}(gd:DifferentiableOn ℝ g Ipar)
    {s t:ℝ}(hs:s∈Ipar)(hst:s<t)(ht:t≤1)(hSplit:g s∉Y)
    (Γ:Set (Curve Ipar ℂ))
    (hPrefix:smoothCurve (fun r:ℝ=>g (0+r*(s-0)))
      (actual_H4_leaf_interval_diff gd le_rfl hs.1 hs.2.le).continuousOn∈Γ)
    (β:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    (hP:∀r∈Ioo (0:I) 1,P a.e (β.path r)=g (s+(r:ℝ)*(t-s)))
    (hC₂:2≤M.lower (C.b (β.path 0).re))(hCR:M.lower (C.b (β.path 0).re)≤M.R.W-2):
    Nonempty (ActualH4SeriesInput M.R.W (periodicH4FullChart C M) U Γ (smoothCurve g gd.continuousOn)):=by
  obtain ⟨z,zd,zm,hRel,zlo,y,zhi⟩:=actual_periodic_H4_middle_coordinate HS HT a b C D hSq M
    (actual_H4_leaf_interval_diff gd hs.1.le hst ht) β hP
  obtain ⟨hB,hT,hL,hR⟩:=actual_H4_marked_coordinate_approaches zlo zhi hC₂ hCR
  exact ⟨⟨g,gd,rfl,s,s,t,hs,fun h=>hSplit (hUY h),le_rfl,hst,ht,
    0,s,le_rfl,hs.1,le_rfl,actual_H4_leaf_interval_diff gd le_rfl hs.1 hs.2.le,hPrefix,
    z,zd,zm,hRel,hB,hT,hL,hR⟩⟩

end GeneralMultibrot.ActualDLRealAttachment
