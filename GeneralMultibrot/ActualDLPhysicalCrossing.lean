/-
DL5 final physical crossing adapter. One SAME literal affine smooth
subcurve of the original completed physical path lies in the
larger-obstacle complement and spans the whole true shared free
side in the chosen larger universal strip. Actual boundary limits
are used only for the original two path endpoints, not for global LC.
-/
module
public import GeneralMultibrot.ActualDLArcOverSharedSide
public import GeneralMultibrot.ActualDLPhysicalExcursionLimits
public import GeneralMultibrot.ActualDLCommonFreeSide
public import GeneralMultibrot.ActualAffineSmoothSubcurve

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S inv_holo)
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve)
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2000000
abbrev Ipar:=Ioo (0:ℝ) 1

/-- Literal smooth larger-obstacle excursion, with both real
endpoints measured in the actual chosen new universal strip. -/
structure PhysicalCrossingWitness {U K T:Set ℂ}(A:RingCoordinates U K)
    (B:RingCoordinates U T)(b:ℝ→ℝ)(u v:ℝ)(g:ℝ→ℂ) where
  s:ℝ
  t:ℝ
  s0:0≤s
  st:s<t
  t1:t≤1
  ζ:ℝ→ℂ
  ζd:DifferentiableOn ℝ ζ Ipar
  ζm:MapsTo ζ Ipar (S B.h)
  eq:∀r∈Ipar,B.P (ζ r)=A.P (g (s+r*(t-s)))
  a:ℝ
  c:ℝ
  start:Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝 (a:ℂ))
  finish:Tendsto ζ (𝓝[<] (1:ℝ)) (𝓝 (c:ℂ))
  side:∀w∈Ioo u v,a≤b w∧b w≤c

/-- Exact DL5 real attached-component crossing, selected from
a genuine already completed original physical path and its actual
old cover lift. The endpoints of the original physical path may be
any points of the smaller compact continuum. -/
theorem actual_DL5_physical_crossing {U K T:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(hTc:IsCompact T)(hKT:K⊆T)
    (A:RingCoordinates U K)(B:RingCoordinates U T)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S B.h))
    (Jm:MapsTo J (S B.h) (S A.h))(Ji:InjOn J (S B.h))
    (Je:∀z∈S B.h,A.P (J z)=B.P z)
    (JImage:J '' S B.h=S A.h∩(A.P ⁻¹'T)ᶜ)
    (hTop:∀r∈Ioo 0 A.h,∃ δ > 0, ∀ z ∈ S B.h, B.h - δ < z.im → r < (J z).im)
    {u v:ℝ}(huv:u<v){b:ℝ→ℝ}(bMono:StrictMonoOn b (Ioo u v))
    (bLim:∀x∈Ioo u v,Tendsto J (𝓝[S B.h] (b x:ℂ)) (𝓝 (x:ℂ)))
    (hFree:∀x∈Ioo u v,RA.axisPhase x∉closure (A.theta '' (T\K)))
    (hRegions:∀z∈T\K,∃ D:PhysicalAttachment T K (U\K),z∈D.B)
    {g Γ:ℝ→ℂ}(hgc:ContinuousOn g (Icc 0 1))(hgd:DifferentiableOn ℝ g Ipar)
    (hgm:MapsTo g Ipar (S A.h))(hΓc:Continuous Γ)
    (hΓ:∀t∈Ipar,Γ t=A.P (g t))(hΓ0:Γ 0∈K)(hΓ1:Γ 1∈K)
    {x y:ℝ}(hx:x≤u)(hy:v≤y)(hg0:g 0=(x:ℂ))(hg1:g 1=(y:ℂ)):
    Nonempty (PhysicalCrossingWitness A B b u v g):=by
  let c:ℝ:=(u+v)/2
  have hc:c∈Ioo u v:=⟨by dsimp [c];linarith,by dsimp [c];linarith⟩
  obtain ⟨s,t,hs,hst,ht,hW,x',hx',y',hy',hC,hD⟩:=actual_complete_free_side_excursion
    hU hK hTc A RA B.chart.af.h_pos Jd Jm Ji JImage hTop hc (bLim _ hc) hFree hRegions hgc hgm hx hy hg0 hg1
  let l:ℝ→ℝ:=fun r=>s+r*(t-s)
  have lc:Continuous l:=by dsimp [l];fun_prop
  have ld:Differentiable ℝ l:=by dsimp [l];fun_prop
  have lm:MapsTo l Ipar (Ioo s t):=by
    intro r hr
    change s<s+r*(t-s)∧s+r*(t-s)<t
    exact ⟨lt_add_of_pos_right _ (mul_pos hr.1 (sub_pos.mpr hst)),by
      have he:=mul_lt_of_lt_one_left (sub_pos.mpr hst) hr.2;linarith⟩
  have lm₀:MapsTo l Ipar Ipar:=fun r hr=>⟨hs.trans_lt (lm hr).1,(lm hr).2.trans_le ht⟩
  have lmC:MapsTo l (Icc (0:ℝ) 1) (Icc 0 1):=by
    intro r hr
    change 0≤s+r*(t-s)∧s+r*(t-s)≤1
    exact ⟨add_nonneg hs (mul_nonneg hr.1 (sub_nonneg.mpr hst.le)),by
      have he:=mul_le_of_le_one_left (sub_nonneg.mpr hst.le) hr.2;linarith⟩
  let γ:=g∘l
  let H:=invFunOn J (S B.h)
  let ζ:=H∘γ
  obtain ⟨Hspec,Hd⟩:=inv_holo (isOpen_S _) Jd Ji
  have hγW:MapsTo γ Ipar (J '' S B.h):=fun r hr=>hW _ (lm hr)
  have hγd:DifferentiableOn ℝ γ Ipar:=hgd.comp ld.differentiableOn lm₀
  have hζd:DifferentiableOn ℝ ζ Ipar:=(Hd.restrictScalars ℝ).comp hγd hγW
  have hζm:MapsTo ζ Ipar (S B.h):=fun r hr=>(Hspec _ (hγW hr)).1
  have hgJ:∀r∈Ipar,ζ r∈S B.h∧γ r=J (ζ r):=fun r hr=>⟨hζm hr,(Hspec _ (hγW hr)).2.symm⟩
  have hζP:∀r∈Ipar,B.P (ζ r)=Γ (l r):=by
    intro r hr
    rw [←Je _ (hζm hr),←(hgJ r hr).2,hΓ _ (lm₀ hr)]
    rfl
  have contact {r:ℝ}{a:ℝ}(hr:r∈Icc 0 1)(hA:ContactWitness A.h B.h J a (g r)):
      Γ r∈T:=by
    by_cases h:r=0
    · rw [h];exact hKT hΓ0
    by_cases h':r=1
    · rw [h'];exact hKT hΓ1
    have hr':r∈Ipar:=⟨lt_of_le_of_ne hr.1 (Ne.symm h),lt_of_le_of_ne hr.2 h'⟩
    obtain ⟨D,_,_,_,hgD,hD⟩:=hA
    rcases hD _ hgD with he|he
    · have hp:0<(g r).im:=(hgm hr').1
      rw [he] at hp;simp at hp
    · rw [hΓ _ hr']
      by_contra hOut
      exact he.2 (JImage.symm ▸ (show g r∈S A.h∩(A.P ⁻¹'T)ᶜ from ⟨he.1,hOut⟩))
  have hsT:Γ s∈T:=contact ⟨hs,hst.le.trans ht⟩ hC
  have htT:Γ t∈T:=contact ⟨hs.trans hst.le,ht⟩ hD
  let β:Path (Γ s) (Γ t):=⟨⟨fun r=>Γ (l r),(hΓc.comp lc).comp continuous_subtype_val⟩,
    by simp [l],by simp [l]⟩
  have hβ:∀r∈Ioo (0:I) 1,β r∈U\T:=by
    intro r hr
    change Γ (l r)∈U\T
    rw [←hζP _ hr]
    exact B.chart.af.maps (hζm hr)
  have hζβ:∀r∈Ipar,B.P (ζ r)=β.extend r:=by
    intro r hr
    rw [Path.extend_apply _ ⟨hr.1.le,hr.2.le⟩]
    exact hζP r hr
  obtain ⟨a,c',hζ0,hζ1⟩:=actual_physical_excursion_new_real_limits hTc B RB β hsT htT hβ hζd.continuousOn hζm hζβ
  have hC':ContactWitness A.h B.h J x' (γ 0):=by simpa [γ,l] using hC
  have hD':ContactWitness A.h B.h J y' (γ 1):=by simpa [γ,l] using hD
  have hSide:=actual_arc_over_common_side_of_contacts A.chart.af.h_pos B.chart.af.h_pos Jd Jm Ji hTop
    bMono bLim (hgc.comp lc.continuousOn lmC) hgJ hx' hy' hC' hD' hζ0 hζ1
  refine ⟨⟨s,t,hs,hst,ht,ζ,hζd,hζm,?_ ,a,c',hζ0,hζ1,hSide⟩⟩
  intro r hr
  rw [hζP _ hr,hΓ _ (lm₀ hr)]

/-- Literal physical affine subcurve inclusion, with the exact new
lift of the same selected arc. -/
theorem PhysicalCrossingWitness.subcurve {U K T:Set ℂ}{A:RingCoordinates U K}{B:RingCoordinates U T}
    {b:ℝ→ℝ}{u v:ℝ}{g:ℝ→ℂ}(hgd:DifferentiableOn ℝ g Ipar)(hgm:MapsTo g Ipar (S A.h))
    (W:PhysicalCrossingWitness A B b u v g):
    Subcurve (smoothCurve (A.P∘g) (A.chart.af.diff.continuousOn.comp hgd.continuousOn hgm))
      (smoothCurve (B.P∘W.ζ) (B.chart.af.diff.continuousOn.comp W.ζd.continuousOn W.ζm)):=by
  have hG:DifferentiableOn ℝ (A.P∘g) Ipar:=(A.chart.af.diff.restrictScalars ℝ).comp hgd hgm
  have hM:MapsTo (fun r:ℝ=>W.s+r*(W.t-W.s)) Ipar Ipar:=by
    intro r hr
    have hp:0<r*(W.t-W.s):=mul_pos hr.1 (sub_pos.mpr W.st)
    have hl:r*(W.t-W.s)<W.t-W.s:=mul_lt_of_lt_one_left (sub_pos.mpr W.st) hr.2
    exact ⟨by linarith [W.s0],by linarith [W.t1]⟩
  obtain ⟨sd,hSub⟩:=GeneralMultibrot.ActualAffineSmoothSubcurve.actual_affine_smooth_subcurve hG
    (sub_ne_zero.mpr W.st.ne') hM
  have hEq:smoothCurve (fun r:ℝ=>(A.P∘g) (W.s+r*(W.t-W.s))) sd.continuousOn=
      smoothCurve (B.P∘W.ζ) (B.chart.af.diff.continuousOn.comp W.ζd.continuousOn W.ζm):=
    smoothCurve_eqOn (fun r hr=>(W.eq r hr).symm)
  exact hEq ▸ hSub

end GeneralMultibrot.ActualDLRealAttachment
