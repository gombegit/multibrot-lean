/-  Actual lagged H4 corner loss on the ORIGINAL transverse set.
The physical middle lives in the earlier sewn disk, not the
original measured disk. Transport the width via the genuine
holomorphic regular lag inclusion; do not identify their charts
or require the whole original leaf to lie in the physical core. -/
module
public import GeneralMultibrot.ActualDLLaggedPhysicalRecord
public import GeneralMultibrot.ActualDLH4CornerPruning
public import GeneralMultibrot.ActualB13H4ArbitraryCornerRetention
public import GeneralMultibrot.ActualALFullRectangleCornerLoss
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLMaximalInitialLift
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.CanonicalActualALCoverPinning GeneralMultibrot.ActualALFullRectangleCornerLoss
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2400000
local notation "Ipar"=>Ioo (0:ℝ) 1

theorem actual_H4_lagged_corner_bad_outer_mass
    {ι κ:Type*}{Y Y':Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y N P h)(HT:Sys Y' N' Q k)(a:Arc P h)(b:Arc Q k){F:ℂ→ℂ}
    (C:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    (E:MarkedCoverIso (P a.f) (Q b.f) F (h a.f) (k b.f))
    (hSq:∀z∈S (h a.e),b.T (C.T z)=E.T (a.T z))(M:MarkedFlower HT b)(hW:5<M.R.W)
    {q:ℂ→ℂ}(qd:DifferentiableOn ℂ q (Bx (M.R.W-2)))(qi:InjOn q (Bx (M.R.W-2)))
    {U:Set ℂ}(hU:IsOpen U){J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J U)(Jn:∀z∈U,deriv J z≠0)
    (T:Set ℝ)(hT:T⊆Ioo 0 (M.R.W-2))
    (s t:T→ℝ)(hST:∀x,0≤s x∧s x<t x∧t x≤1)
    (v:T→ℝ→ℂ)(vd:∀x,DifferentiableOn ℝ (v x) Ipar)(vm:∀x,MapsTo (v x) Ipar U)
    (hProj:∀x:T,∀r∈Ipar,J (v x r)=q (linePt x r))
    (β:∀x:T,ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    (hMid:∀x:T,∀r∈Ioo (0:I) 1,P a.e ((β x).path r)=v x (s x+(r:ℝ)*(t x-s x)))
    (right:Bool)
    (B:Set ℝ)(hBT:B⊆T)
    (hBad:∀x:B,if right then M.R.W-2<M.lower (C.b ((β ⟨x,hBT x.2⟩).path 0).re)
      else M.lower (C.b ((β ⟨x,hBT x.2⟩).path 0).re)<2):
    volume B≤3:=by
  obtain ⟨Ld,Ln⟩:=actual_periodic_H4_chart_regular HS HT a b C M
  let u:B→T:=fun x=>⟨x,hBT x.2⟩
  let g:B→ℝ→ℂ:=fun x r=>v (u x) (s (u x)+r*(t (u x)-s (u x)))
  have hPar(x:B):MapsTo (fun r:ℝ=>s (u x)+r*(t (u x)-s (u x))) Ipar Ipar:=by
    intro r hr
    obtain ⟨h0,h1,h2⟩:=hST (u x)
    have hp:=sub_pos.mpr h1
    exact ⟨by nlinarith[mul_pos hr.1 hp],by nlinarith[mul_lt_mul_of_pos_right hr.2 hp]⟩
  have gd(x:B):DifferentiableOn ℝ (g x) Ipar:=(vd (u x)).comp (by fun_prop) (hPar x)
  have gm(x:B):MapsTo (g x) Ipar U:=(vm (u x)).comp (hPar x)
  let Γ:Set (Curve Ipar ℂ):=range fun x:B=>smoothCurve (g x) (gd x).continuousOn
  have hWΓ:width volume Γ≤3:=by
    apply actual_AL_physical_rectangle_one_corner_width hW Ld Ln right Γ
    rintro γ ⟨x,rfl⟩
    obtain ⟨z,zd,zm,hRel,zlo,y,zhi⟩:=actual_periodic_H4_middle_coordinate HS HT a b C E hSq M
      (gd x) (β (u x)) (hMid (u x))
    have hLow:∀ᶠ r:ℝ in 𝓝[>] 0,r∈Ipar:=Ioo_mem_nhdsGT one_pos
    have hHigh:∀ᶠ r:ℝ in 𝓝[<] 1,r∈Ipar:=Ioo_mem_nhdsLT one_pos
    refine ⟨z,zd,zm,smoothCurve_eqOn hRel,?_,?_,?_⟩
    · intro t' ht'
      have he:=zlo.eventually ((isOpen_lt continuous_im continuous_const).mem_nhds
        (show (M.lower (C.b ((β (u x)).path 0).re):ℂ).im<t' by simpa using ht'))
      exact (hLow.and he).exists
    · intro t' ht'
      have he:=zhi.eventually ((isOpen_lt continuous_const continuous_im).mem_nhds
        (show t'<((M.upper y:ℂ)+Complex.I).im by simpa using ht'))
      exact (hHigh.and he).exists
    · have hBad':if right then M.R.W-2<M.lower (C.b ((β (u x)).path 0).re) else
          M.lower (C.b ((β (u x)).path 0).re)<2:=hBad x
      cases right
      · simp only [Bool.false_eq_true,if_false] at hBad' ⊢
        intro t' ht'
        have he:=zlo.eventually ((isOpen_lt continuous_re continuous_const).mem_nhds
          (show (M.lower (C.b ((β (u x)).path 0).re):ℂ).re<t' by simpa using hBad'.trans ht'))
        exact (hLow.and he).exists
      · simp only [if_true] at hBad' ⊢
        intro t' ht'
        have he:=zlo.eventually ((isOpen_lt continuous_const continuous_re).mem_nhds
          (show t'<(M.lower (C.b ((β (u x)).path 0).re):ℂ).re by simpa using ht'.trans hBad'))
        exact (hLow.and he).exists
  apply le_trans _ hWΓ
  apply actual_outer_family_lift_lower qd qi B (hBT.trans hT) hU Jd Jn Γ
  rintro γ ⟨x,hx,hx',rfl⟩
  let x':B:=⟨x,hx⟩
  have hDiff:DifferentiableOn ℝ (fun r:ℝ=>q (linePt x r)) Ipar:=
    (qd.restrictScalars ℝ).comp (by unfold linePt;fun_prop) (fun _ hr=>GeneralMultibrot.CanonicalQuadCore.bx_pt hx' hr)
  have hpos:0<t (u x')-s (u x'):=sub_pos.mpr (hST (u x')).2.1
  obtain ⟨dd,hOverflow⟩:=GeneralMultibrot.ActualAffineSmoothSubcurve.actual_affine_smooth_subcurve
    hDiff hpos.ne' (hPar x')
  have hE:EqOn (J∘g x') (fun r:ℝ=>q (linePt x (s (u x')+r*(t (u x')-s (u x'))))) Ipar:=by
    intro r hr
    exact hProj (u x') _ (hPar x' hr)
  refine ⟨g x',gd x',gm x',⟨x',rfl⟩,?_⟩
  rw[smoothCurve_eqOn hE]
  exact hOverflow

theorem actual_H4_lagged_arbitrary_retained
    {ι κ:Type*}{Y Y':Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y N P h)(HT:Sys Y' N' Q k)(a:Arc P h)(b:Arc Q k){F:ℂ→ℂ}
    (C:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    (E:MarkedCoverIso (P a.f) (Q b.f) F (h a.f) (k b.f))
    (hSq:∀z∈S (h a.e),b.T (C.T z)=E.T (a.T z))(M:MarkedFlower HT b)(hW:5<M.R.W)
    {q:ℂ→ℂ}(qd:DifferentiableOn ℂ q (Bx (M.R.W-2)))(qi:InjOn q (Bx (M.R.W-2)))
    {U:Set ℂ}(hU:IsOpen U){J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J U)(Jn:∀z∈U,deriv J z≠0)
    (T:Set ℝ)(hT:T⊆Ioo 0 (M.R.W-2))
    (s t:T→ℝ)(hST:∀x,0≤s x∧s x<t x∧t x≤1)
    (v:T→ℝ→ℂ)(vd:∀x,DifferentiableOn ℝ (v x) Ipar)(vm:∀x,MapsTo (v x) Ipar U)
    (hProj:∀x:T,∀r∈Ipar,J (v x r)=q (linePt x r))
    (β:∀x:T,ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    (hMid:∀x:T,∀r∈Ioo (0:I) 1,P a.e ((β x).path r)=v x (s x+(r:ℝ)*(t x-s x)))
    {η:ℝ}(hη:0≤η)(hη':η<1)(hBudget:6≤η*(M.R.W-2))
    (hMass:ENNReal.ofReal ((1-η)*(M.R.W-2))≤volume T):
    ∃T':Set ℝ,∃hSub:T'⊆T,
      ENNReal.ofReal ((1-2*η)*(M.R.W-2))≤volume T'∧
      ∀x:T',let z:=M.lower (C.b ((β ⟨x,hSub x.2⟩).path 0).re)
        2≤z∧z≤M.R.W-2:=by
  let L:Set ℝ:={x|∃hx:x∈T,M.lower (C.b ((β ⟨x,hx⟩).path 0).re)<2}
  let R:Set ℝ:={x|∃hx:x∈T,M.R.W-2<M.lower (C.b ((β ⟨x,hx⟩).path 0).re)}
  have hLT:L⊆T:=fun x hx=>hx.choose
  have hRT:R⊆T:=fun x hx=>hx.choose
  have hL:volume L≤3:=actual_H4_lagged_corner_bad_outer_mass HS HT a b C E hSq M hW qd qi
    hU Jd Jn T hT s t hST v vd vm hProj β hMid false L hLT (by intro x;simpa using x.2.choose_spec)
  have hR:volume R≤3:=actual_H4_lagged_corner_bad_outer_mass HS HT a b C E hSq M hW qd qi
    hU Jd Jn T hT s t hST v vd vm hProj β hMid true R hRT (by intro x;simpa using x.2.choose_spec)
  obtain ⟨T',hSub,hDL,hDR,hM⟩:=actual_H4_arbitrary_corner_retention
    (show 0<M.R.W-2 by linarith) hη hη' hBudget T hT hMass L R hL hR
  refine ⟨T',hSub,hM,fun x=>⟨?_,?_⟩⟩
  · by_contra! hn
    exact disjoint_left.1 hDL x.2 ⟨hSub x.2,hn⟩
  · by_contra! hn
    exact disjoint_left.1 hDR x.2 ⟨hSub x.2,hn⟩

end GeneralMultibrot.ActualDLRealAttachment
