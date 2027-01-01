/-
DL5 standard form on the true finite sorted ordinary side list.
Both physical endpoints are attached components, with distinct
real marks. Reverse the same physical parameter when needed;
the selected literal side arc is still a genuine subcurve
of the original physical source path.
-/
module
public import GeneralMultibrot.ActualDLMixedPhysicalCrossing
public import GeneralMultibrot.ActualDLInverseFiniteSideMarks
public import GeneralMultibrot.ActualDLSubcurveChain

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLInverseFiniteSideMarks
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2400000
local notation "Ipar" => Ioo (0:ℝ) 1

structure StandardSideWitness {U K T:Set ℂ}(A:RingCoordinates U K)(B:RingCoordinates U T)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(J:ℂ→ℂ)
    {m:ℕ}(r:ℕ→ℝ)(γ:Curve Ipar ℂ) where
  g:ℝ→ℂ
  gd:DifferentiableOn ℝ g Ipar
  gm:MapsTo g Ipar (S A.h)
  gSimple:InjOn (A.P∘g) Ipar
  gSub:Subcurve γ (smoothCurve (A.P∘g) (A.chart.af.diff.continuousOn.comp gd.continuousOn gm))
  i:Fin m
  n:ℤ
  b:ℝ→ℝ
  mono:StrictMonoOn b (Ioo (r i+n) (r (i+1)+n))
  back:∀x∈Ioo (r i+n) (r (i+1)+n),Tendsto J (𝓝[S B.h] (b x:ℂ)) (𝓝 (x:ℂ))
  free:∀x∈Ioo (r i+n) (r (i+1)+n),RA.axisPhase x∉closure (A.theta '' (T\K))
  arc:PhysicalCrossingWitness A B b (r i+n) (r (i+1)+n) g

/-- True direction-aware standard-form DL5 on the one finite
physical side list. No assumed physical subcurve or arbitrary
orientation choice remains. -/
theorem actual_standard_side_extraction {U K T:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(hT:IsCompact T)(hTU:T⊆U)(hKT:K⊆T)
    (A:RingCoordinates U K)(B:RingCoordinates U T)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S B.h))(Jm:MapsTo J (S B.h) (S A.h))
    (Ji:InjOn J (S B.h))(Je:∀z∈S B.h,A.P (J z)=B.P z)
    (JImage:J '' S B.h=S A.h∩(A.P ⁻¹'T)ᶜ)
    (hTop:∀r∈Ioo 0 A.h,∃ δ > 0, ∀ z ∈ S B.h, B.h - δ < z.im → r < (J z).im)
    (hRegions:∀z∈T\K,∃D:PhysicalAttachment T K (U\K),z∈D.B)
    {C:Set ℂ}{m:ℕ}(r:ℕ→ℝ)(hlt:∀i<m,r i<r (i+1))(hper:r m=r 0+1)
    (hCover:∀x:ℝ,RA.axisPhase x∈C↔∃i:Fin m,∃n:ℤ,x=r i+n)
    (hC:∀q∈closure (A.theta '' (T\K)),‖q‖=1→q∈C)
    {g Γ:ℝ→ℂ}(gc:Continuous g)(gd:DifferentiableOn ℝ g Ipar)
    (gm:MapsTo g Ipar (S A.h))(gSimple:InjOn (A.P∘g) Ipar)
    (Γc:Continuous Γ)(hΓ:∀t∈Ipar,Γ t=A.P (g t))
    (hΓ0:Γ 0∈T)(hΓ1:Γ 1∈T)
    (h₀:g 0∈S A.h∧A.P (g 0)∈T\K)(h₁:g 1∈S A.h∧A.P (g 1)∈T\K)
    (D D':LiftedAttachment T K (U\K) A.theta A.P A.h RA)
    (hL:g 0∈D.region)(hR:g 1∈D'.region)(hne:D.mark≠D'.mark):
    Nonempty (StandardSideWitness A B RA J (m:=m) r (smoothCurve (A.P∘g) (A.chart.af.diff.continuousOn.comp gd.continuousOn gm))) := by
  let γ:=smoothCurve (A.P∘g) (A.chart.af.diff.continuousOn.comp gd.continuousOn gm)
  have forward {w Ξ:ℝ→ℂ}(wc:Continuous w)(wd:DifferentiableOn ℝ w Ipar)
      (wm:MapsTo w Ipar (S A.h))(wi:InjOn (A.P∘w) Ipar)
      (Ξc:Continuous Ξ)(he:∀t∈Ipar,Ξ t=A.P (w t))(hΞ0:Ξ 0∈T)(hΞ1:Ξ 1∈T)
      (h0:w 0∈S A.h∧A.P (w 0)∈T\K)(h1:w 1∈S A.h∧A.P (w 1)∈T\K)
      (D₀ D₁:LiftedAttachment T K (U\K) A.theta A.P A.h RA)
      (hD₀:w 0∈D₀.region)(hD₁:w 1∈D₁.region)(hOrder:D₀.mark<D₁.mark)
      (hSub:Subcurve γ (smoothCurve (A.P∘w) (A.chart.af.diff.continuousOn.comp wd.continuousOn wm))):
      Nonempty (StandardSideWitness A B RA J (m:=m) r γ):=by
    have hx:RA.axisPhase D₀.mark∈C:=hC _ D₀.phase_in_obstacle_closure (RA.axisPhase_norm _)
    have hy:RA.axisPhase D₁.mark∈C:=hC _ D₁.phase_in_obstacle_closure (RA.axisPhase_norm _)
    obtain ⟨i,n,eq₀,hab,hRight,hFree⟩:=actual_full_side_between_marks RA r hlt hper hCover hx hy hOrder
    let a:=r i+(n:ℝ)
    let b:=r (i+1)+(n:ℝ)
    have hab':a<b:=hab
    have hF:∀x∈Ioo a b,RA.axisPhase x∉closure (A.theta '' (T\K)):=fun x hx h=>
      hFree x hx (hC _ h (RA.axisPhase_norm _))
    obtain ⟨Bmap,_,bm,hB⟩:=actual_nested_free_side_transition hU hT hTU hKT A B RA Jd Ji Je JImage hab' hF
    have he₀:w 0=(D₀.mark:ℂ)∨(w 0∈S A.h∧A.P (w 0)∈T\K∧
        w 0∈leftAttachmentRegions (T:=T) (K:=K) (Y:=U\K) RA a):=
      Or.inr ⟨h0.1,h0.2,mem_iUnion.mpr ⟨⟨D₀,eq₀.le⟩,hD₀⟩⟩
    have he₁:w 1=(D₁.mark:ℂ)∨(w 1∈S A.h∧A.P (w 1)∈T\K∧
        w 1∈rightAttachmentRegions (T:=T) (K:=K) (Y:=U\K) RA b):=
      Or.inr ⟨h1.1,h1.2,mem_iUnion.mpr ⟨⟨D₁,hRight⟩,hD₁⟩⟩
    obtain ⟨G⟩:=actual_DL5_mixed_physical_crossing hU hK hT A B RA RB Jd Jm Ji Je JImage hTop
      hab' bm (fun x hx=>(hB x hx).2) hF hRegions wc.continuousOn wd wm Ξc he hΞ0 hΞ1
      eq₀.le hRight he₀ he₁
    exact ⟨⟨w,wd,wm,wi,hSub,i,n,Bmap,bm,fun x hx=>(hB x hx).2,hF,G⟩⟩
  rcases lt_or_gt_of_ne hne with hlt'|hgt'
  · exact forward gc gd gm gSimple Γc hΓ hΓ0 hΓ1 h₀ h₁ D D' hL hR hlt' (actual_subcurve_refl γ)
  let v:ℝ→ℝ:=fun t=>1-t
  have vc:Continuous v:=continuous_const.sub continuous_id
  have vd:Differentiable ℝ v:=by dsimp [v];fun_prop
  have vm:MapsTo v Ipar Ipar:=fun t ht=>⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  let w:=g∘v
  let Ξ:=Γ∘v
  have wd:DifferentiableOn ℝ w Ipar:=gd.comp vd.differentiableOn vm
  have wm:MapsTo w Ipar (S A.h):=gm.comp vm
  have wi:InjOn (A.P∘w) Ipar:=by
    intro s hs t ht he
    have he':v s=v t:=gSimple (vm hs) (vm ht) he
    dsimp [v] at he'
    linarith
  have hSub:Subcurve γ (smoothCurve (A.P∘w) (A.chart.af.diff.continuousOn.comp wd.continuousOn wm)):=by
    have hG:DifferentiableOn ℝ (A.P∘g) Ipar:=(A.chart.af.diff.restrictScalars ℝ).comp gd gm
    have hW:DifferentiableOn ℝ (fun t:ℝ=>(A.P∘g) (1-t)) Ipar:=hG.comp vd.differentiableOn vm
    exact actual_reverse_smooth_subcurve hG hW
  exact forward (gc.comp vc) wd wm wi (Γc.comp vc) (fun t ht=>hΓ _ (vm ht))
    (by simpa [Ξ,v] using hΓ1) (by simpa [Ξ,v] using hΓ0)
    (by simpa [w,v] using h₁) (by simpa [w,v] using h₀) D' D
    (by simpa [w,v] using hR) (by simpa [w,v] using hL) hgt' hSub

end GeneralMultibrot.ActualDLRealAttachment
