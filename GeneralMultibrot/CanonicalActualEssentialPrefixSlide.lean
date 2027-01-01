/-
Private general-degree Multibrot.  An essential fine gap may start
on the periodic part of an attached critical island; the original
and the avoiding replacement can land on opposite sides of the
selected vertical representative inside the SAME coarse marked side.
Their short initial fine rectangle need avoid only the actual coarse
BOUNDING MARK RAY, not the selected vertical.  Pin the actual
fine→coarse universal lift at the original initial portion, connect
to the new initial portion in that rectangle, and prove its
completed lifted real endpoint is on precisely the original coarse
side.  The new physical representative itself avoids the vertical.
No unproved continuity at a nonlocally connected tip.
-/
module
public import GeneralMultibrot.CanonicalActualPeriodicSameFlowerDescent
public import GeneralMultibrot.CanonicalActualEssentialInverseGap

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalDeckStrip
set_option maxHeartbeats 2500000

lemma reverse_terminal_time_eq_initial (t v : I) :
    unitInterval.symm (Icc.convexComb (unitInterval.symm t) (1:I) v)=
      Icc.convexComb (0:I) t (unitInterval.symm v) := by
  apply Subtype.ext
  change 1-((Icc.convexComb (unitInterval.symm t) (1:I) v:I):ℝ)=
    ((Icc.convexComb (0:I) t (unitInterval.symm v):I):ℝ)
  rw [Icc.coe_convexComb,Icc.coe_convexComb]
  change 1-((1-(v:ℝ))*(1-(t:ℝ))+(v:ℝ)*1)=
    (1-(1-(v:ℝ)))*0+(1-(v:ℝ))*(t:ℝ)
  ring

/-- True essential-prefix slide. The old coarse path is already
lifted from x to its actual interior contact (or outer marked end).
The new physical representative may cross the old side point only
during endpoint sliding; its actual positive path avoids D₀'s
obstacle. The new lower coarse limit has the SAME original lifted
side and the exact new circular phase. -/
theorem actual_essential_prefix_same_real_side
    {K O Y Z : Set ℂ} {φ θ P Q : ℂ→ℂ} {h k e f : ℝ} {N : Filter ℂ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K) (hKn : K.Nonempty)
    (hO : IsOpen O) (hOs : IsSimplyConnected O) (hOb : Bornology.IsBounded O) (hKO : K⊆O)
    (hYK : Y⊆Kᶜ) (hOY : O\K⊆Y) (hZY : Z⊆Y)
    (B : UniversalEnd Y (𝓝ˢ K) θ Q k) (R' : ReflectedOrdinaryEnd θ Q k)
    (F : AF Z N P h)
    {r : ℝ→ℂ} (hrc : Continuous r) (hr0 : r 0∈K) (hr1 : r 1∈frontier O)
    (hrm : MapsTo r (Ioo 0 1) (O\K)) (hrI : InjOn r (Ioo 0 1))
    {a b x : ℝ} (hab : a<b) (hb1 : b<a+1) (hx : x∈Ioo a b)
    (hrPhase : Tendsto (θ∘r) (𝓝[>] (0:ℝ)) (𝓝 (R'.axisPhase a)))
    {J L J' L' : Set ℝ} (αF : ProperIdealPath h 0 e J L)
    (βF : ProperIdealPath h 0 f J' L')
    {p q p' q' cEnd : ℂ} (old : Path p q) (new : Path p' q')
    (oldCoarse : Path (x:ℂ) cEnd)
    (hOldFine : ∀ t∈Ioo (0:I) 1,old t=P (αF.path t))
    (hNewFine : ∀ t∈Ioo (0:I) 1,new t=P (βF.path t))
    (hCoarse : ∀ t∈Ioo (0:I) 1,oldCoarse t∈S k)
    (hOldCoarse : ∀ t∈Ioo (0:I) 1,Q (oldCoarse t)=old t)
    {qPhase : ℂ} (hq : qPhase∈R'.axisPhase '' Ioo a b)
    (hqL : Tendsto (θ∘new.symm.extend) (𝓝[<] (1:ℝ)) (𝓝 qPhase))
    {l u τ : ℝ} (hτ : 0<τ)
    (hα0 : (αF.path 0).re∈Ioo l u) (hβ0 : (βF.path 0).re∈Ioo l u)
    (hLow : ∀ z∈S h,z∈lowRect l u τ→P z∈(O\K)\(r '' Icc 0 1))
    {D₀ : Set ℂ} (hNewAvoid : ∀ t∈Ioo (0:I) 1,new t∈D₀) :
    ∃ T : ℂ→ℂ,DifferentiableOn ℂ T (S h)∧MapsTo T (S h) (S k)∧
      (∀ z∈S h,Q (T z)=P z)∧
      (∀ t∈Ioo (0:I) 1,T (αF.path t)=oldCoarse t)∧
      ∃ y∈Ioo a b,R'.axisPhase y=qPhase∧
        Tendsto (T∘(actualProperPath βF).extend) (𝓝[>] (0:ℝ)) (𝓝[S k] (y:ℂ)) := by
  obtain ⟨V,j,U,hFib,⟨R₀⟩⟩ := actual_one_hole_universal_end E hK hKn hO hOs hOb hKO
  obtain ⟨s₀,hs₀,hPre⟩ := actual_truncate_lower_path_low_rect αF hτ hα0
  obtain ⟨t₀,ht₀,hPost⟩ := actual_truncate_lower_path_low_rect βF hτ hβ0
  let s : I := ⟨(s₀:ℝ)/2,(div_pos hs₀.1 (by norm_num)).le,by linarith [show (s₀:ℝ)<1 from hs₀.2]⟩
  let t : I := ⟨(t₀:ℝ)/2,(div_pos ht₀.1 (by norm_num)).le,by linarith [show (t₀:ℝ)<1 from ht₀.2]⟩
  have hsi : s∈Ioo (0:I) 1 := ⟨div_pos hs₀.1 (by norm_num),by change (s₀:ℝ)/2<1;linarith [show (s₀:ℝ)<1 from hs₀.2]⟩
  have hti : t∈Ioo (0:I) 1 := ⟨div_pos ht₀.1 (by norm_num),by change (t₀:ℝ)/2<1;linarith [show (t₀:ℝ)<1 from ht₀.2]⟩
  have hsLe : s≤s₀ := by change (s₀:ℝ)/2≤s₀;linarith [show 0<(s₀:ℝ) from hs₀.1]
  have htLe : t≤t₀ := by change (t₀:ℝ)/2≤t₀;linarith [show 0<(t₀:ℝ) from ht₀.1]
  let z : S h := ⟨αF.path s,αF.interior s hsi⟩
  let w : S h := ⟨βF.path t,βF.interior t hti⟩
  let zc : S k := ⟨oldCoarse s,hCoarse s hsi⟩
  let D := (O\K)\(r '' Icc 0 1)
  obtain ⟨μ,hμ⟩ := actual_fine_low_rectangle_join F (x:=z) (y:=w) (hPre s ⟨hsi.1,hsLe⟩)
    (hPost t ⟨hti.1,htLe⟩) hLow
  let α : Path p (P z) := (old.subpath 0 s).cast old.source.symm (hOldFine s hsi).symm
  let αLift : Path (x:ℂ) (zc:ℂ) := (oldCoarse.subpath 0 s).cast oldCoarse.source.symm rfl
  have hTime {c₀ c₁ : I} (hc₀ : c₀∈Ioo (0:I) 1) (hle : c₀≤c₁) (hc₁ : c₁<1)
      (v : I) (hv : 0<v) : Icc.convexComb (0:I) c₀ v∈Ioo (0:I) 1∧
      Icc.convexComb (0:I) c₀ v∈Ioc (0:I) c₁ := by
    have hp : 0<Icc.convexComb (0:I) c₀ v := by
      change 0<((Icc.convexComb (0:I) c₀ v:I):ℝ)
      rw [Icc.coe_convexComb,show ((0:I):ℝ)=0 from rfl,mul_zero,zero_add]
      exact mul_pos hv hc₀.1
    have hL := (Icc.convexComb_le (show (0:I)≤c₀ from c₀.2.1) v).trans hle
    exact ⟨⟨hp,hL.trans_lt hc₁⟩,hp,hL⟩
  have hα (v : I) (hv : 0<v) : α v∈D := by
    change old (Icc.convexComb (0:I) s v)∈D
    rw [hOldFine _ (hTime hsi hsLe hs₀.2 v hv).1]
    exact hLow _ (αF.interior _ (hTime hsi hsLe hs₀.2 v hv).1) (hPre _ (hTime hsi hsLe hs₀.2 v hv).2)
  have hαm (v : I) (hv : 0<v) : αLift v∈S k := hCoarse _ (hTime hsi hsLe hs₀.2 v hv).1
  have hαEq (v : I) (hv : 0<v) : Q (αLift v)=α v := hOldCoarse _ (hTime hsi hsLe hs₀.2 v hv).1
  let t' := unitInterval.symm t
  have ht' : t'<1 := by change 1-(t:ℝ)<1; exact sub_lt_self _ hti.1
  let ρ : Path (P w) p' := (new.symm.subpath t' 1).cast
    (by change P w=new (unitInterval.symm (unitInterval.symm t));rw [unitInterval.symm_symm,hNewFine t hti])
    new.symm.target.symm
  have hρEq (v : I) : ρ v=new (Icc.convexComb (0:I) t (unitInterval.symm v)) := by
    change new (unitInterval.symm (Icc.convexComb (unitInterval.symm t) (1:I) v))=_
    rw [reverse_terminal_time_eq_initial]
  have hρ (v : I) (hv : v<1) : ρ v∈D := by
    rw [hρEq]
    have hv' : 0<unitInterval.symm v := by change 0<1-(v:ℝ);exact sub_pos.mpr hv
    obtain ⟨h1,h2⟩ := hTime hti htLe ht₀.2 (unitInterval.symm v) hv'
    rw [hNewFine _ h1]
    exact hLow _ (βF.interior _ h1) (hPost _ h2)
  have hρD₀ (v : I) (hv : v<1) : ρ v∈D₀ := by
    rw [hρEq]
    exact hNewAvoid _ (hTime hti htLe ht₀.2 (unitInterval.symm v)
      (by change 0<1-(v:ℝ);exact sub_pos.mpr hv)).1
  have hαL : Tendsto αLift.extend (𝓝[>] (0:ℝ)) (𝓝[S k] (x:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [Path.extend_zero] using ((αLift.continuous_extend.continuousAt (x:=(0:ℝ))).tendsto.mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with v hv
      rw [Path.extend_apply _ ⟨hv.1.le,hv.2.le⟩]
      exact hαm _ hv.1
  have hαPhase : Tendsto (θ∘α.extend) (𝓝[>] (0:ℝ)) (𝓝 (R'.axisPhase x)) := by
    refine ((actual_reflected_general_phase R' x).comp hαL).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with v hv
    change θ (Q (αLift.extend v))=θ (α.extend v)
    rw [Path.extend_apply _ ⟨hv.1.le,hv.2.le⟩,Path.extend_apply _ ⟨hv.1.le,hv.2.le⟩,hαEq _ hv.1]
  have hρPhase : Tendsto (θ∘ρ.extend) (𝓝[<] (1:ℝ)) (𝓝 qPhase) :=
    actual_terminal_subpath_phase new.symm ht' hqL _
  obtain ⟨T,Td,Tm,Te,Tz,y,hy,η,hyq,hη⟩ :=
    actual_AL_avoiding_prefix_deck_exact_tail (D:=D) (D₀:=D₀)
      E hK hO hKO hYK hOY hZY U B R₀ R' F hFib hrc hr0 hr1 hrm hrI hab hb1 hx hrPhase
      α αLift μ ρ (hD:=sdiff_subset) (hDavoid:=fun z hz v hv he=>hz.2 ⟨v,⟨hv.1.le,hv.2.le⟩,he.symm⟩)
      hα hμ hρ hαm hαEq hq hαPhase hρPhase hρD₀
  have hOldEq : ∀ v∈Ioo (0:I) 1,T (αF.path v)=oldCoarse v :=
    B.af.uniq isPreconnected_Ioo (Td.continuousOn.comp αF.path.continuous.continuousOn αF.interior)
      oldCoarse.continuous.continuousOn (Tm.comp αF.interior)
      (fun v hv=>(Te _ (αF.interior v hv)).trans ((hOldCoarse v hv).trans (hOldFine v hv)).symm) hsi Tz
  let ξ : I→ℂ := fun v=>T (βF.path (Icc.convexComb (0:I) t v))
  have hξm : MapsTo ξ (Ioc (0:I) 1) (S k) := fun v hv=>
    Tm (βF.interior _ (hTime hti htLe ht₀.2 v hv.1).1)
  have hξc : ContinuousOn ξ (Ioc (0:I) 1) :=
    Td.continuousOn.comp (βF.path.continuous.comp (Icc.continuous_convexComb (0:I) t)).continuousOn
      (fun v hv=>βF.interior _ (hTime hti htLe ht₀.2 v hv.1).1)
  have hηm : MapsTo η (Ioc (0:I) 1) (S k) := fun v hv=>(hη v hv.1).1
  have hEq : ∀ v∈Ioc (0:I) 1,Q (η v)=Q (ξ v) := by
    intro v hv
    rw [(hη v hv.1).2.2,hρEq,unitInterval.symm_symm]
    change new (Icc.convexComb (0:I) t v)=Q (T (βF.path (Icc.convexComb (0:I) t v)))
    rw [Te _ (βF.interior _ (hTime hti htLe ht₀.2 v hv.1).1),hNewFine _ (hTime hti htLe ht₀.2 v hv.1).1]
  have hPin : η 1=ξ 1 := by rw [η.target];change T (βF.path t)=T (βF.path (Icc.convexComb (0:I) t 1));rw [Icc.convexComb_one]
  have hAll := B.af.uniq isPreconnected_Ioc η.continuous.continuousOn hξc hηm hEq
    (show (1:I)∈Ioc (0:I) 1 by constructor <;> norm_num) hPin
  refine ⟨T,Td,Tm,Te,hOldEq,y,hy,hyq,?_⟩
  have hηlim : Tendsto η.extend (𝓝[>] (0:ℝ)) (𝓝[S k] (y:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [Path.extend_zero] using η.continuous_extend.continuousAt.tendsto.mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with v hv
      rw [Path.extend_apply _ ⟨hv.1.le,hv.2.le⟩]
      exact hηm ⟨hv.1,hv.2.le⟩
  have htPos : (0:ℝ)<t := hti.1
  have hScale : Tendsto (fun v :ℝ=>v/(t:ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa [div_eq_mul_inv,mul_comm] using actual_positive_scale_lower_nhds (inv_pos.mpr htPos)
  refine (hηlim.comp hScale).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT htPos] with v hv
  have hv' : v/(t:ℝ)∈Ioo (0:ℝ) 1 := ⟨div_pos hv.1 htPos,(div_lt_one htPos).mpr hv.2⟩
  let u₀ : I := ⟨v/(t:ℝ),hv'.1.le,hv'.2.le⟩
  have hv1 : v<1 := hv.2.trans hti.2
  change η.extend (v/(t:ℝ))=T ((actualProperPath βF).extend v)
  rw [Path.extend_apply _ ⟨hv'.1.le,hv'.2.le⟩,Path.extend_apply _ ⟨hv.1.le,hv1.le⟩]
  change η u₀=T (βF.path ⟨v,⟨hv.1.le,hv1.le⟩⟩)
  rw [hAll u₀ ⟨hv'.1,hv'.2.le⟩]
  change T (βF.path (Icc.convexComb (0:I) t u₀))=T (βF.path ⟨v,⟨hv.1.le,hv1.le⟩⟩)
  congr 2
  apply Subtype.ext
  rw [Icc.coe_convexComb]
  change (1-v/(t:ℝ))*0+v/(t:ℝ)*(t:ℝ)=v
  field_simp
  simp

end GeneralMultibrot.CanonicalFullContinuum
