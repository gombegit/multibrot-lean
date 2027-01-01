/-
Private general-degree Multibrot. Coarse avoiding fan-prefix endpoint
is pinned to the same actual lifted fine middle component as the
original coarse path. First normalize the physical prefix in its
one-hole neighborhood to the original real lower mark; common
initial lift equality and uniqueness on the actual middle fix the
hit point. Reverse the final true tip-ray tail: an avoiding proper
start at the correct original coarse side, ending at the EXACT hit
lifted by the original fine cover map.
-/
module
public import GeneralMultibrot.CanonicalActualFanPrefixPhysical

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
set_option maxHeartbeats 1800000

/-- Actual lift equality extends from the pinned lower germ to the
entire half-open interval by uniqueness of the genuine local cover. -/
theorem actual_same_lower_lift_all {Y : Set ℂ} {N : Filter ℂ} {P : ℂ→ℂ} {h : ℝ}
    (A : AF Y N P h) {x : ℝ} {ζ ξ : ℝ→ℂ}
    (hζ : Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝[S h] (x:ℂ)))
    (hξ : Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝[S h] (x:ℂ)))
    (hζc : ContinuousOn ζ (Ioc 0 1)) (hξc : ContinuousOn ξ (Ioc 0 1))
    (hζm : MapsTo ζ (Ioc 0 1) (S h)) (hξm : MapsTo ξ (Ioc 0 1) (S h))
    (he : ∀ t∈Ioc (0:ℝ) 1,P (ζ t)=P (ξ t)) :
    ∀ t∈Ioc (0:ℝ) 1,ζ t=ξ t := by
  have hEv' : ∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have hEv : ∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ioc (0:ℝ) 1 := hEv'.mono fun _ ht=>⟨ht.1,ht.2.le⟩
  obtain ⟨t,ht,ht'⟩ := (hEv.and (actual_same_lower_lift_germ A hζ hξ
    (hEv.mono fun t ht=>he t ht))).exists
  exact A.uniq isPreconnected_Ioc hζc hξc hζm he ht ht'

/-- Actual completed coarse prefix whose middle is a true fine lift.
The output is an avoiding proper tip-ray tail with the original
coarse marked side and its terminal point in the SAME coarse lift
of that fine middle. It is not just a choice of a circular label. -/
theorem actual_AL_avoiding_prefix_deck {K U Y Z : Set ℂ} {φ θ P Q V : ℂ→ℂ}
    {h k j : ℝ} {N : Filter ℂ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U)
    (hYK : Y⊆Kᶜ) (hUY : U\K⊆Y) (hZY : Z⊆Y)
    (A : UniversalEnd (U\K) (𝓝ˢ K) θ V j) (B : UniversalEnd Y (𝓝ˢ K) θ Q k)
    (R : ReflectedOrdinaryEnd θ V j) (R' : ReflectedOrdinaryEnd θ Q k)
    (F : AF Z N P h)
    (hFib : ∀ z∈S j,∀ w∈S j,V z=V w→∃ n : ℤ,w=z+n)
    {r : ℝ→ℂ} (hrc : Continuous r) (hr0 : r 0∈K) (hr1 : r 1∈frontier U)
    (hrm : MapsTo r (Ioo 0 1) (U\K)) (hrI : InjOn r (Ioo 0 1))
    {a b x : ℝ} (hab : a<b) (hb1 : b<a+1) (hx : x∈Ioo a b)
    (hrPhase : Tendsto (θ∘r) (𝓝[>] (0:ℝ)) (𝓝 (R'.axisPhase a)))
    {p ptip : ℂ} {z w : S h} {zc : S k}
    (α : Path p (P z)) (αLift : Path (x:ℂ) (zc:ℂ)) (μ : Path z w) (ρ : Path (P w) ptip)
    {D : Set ℂ} (hD : D⊆U\K)
    (hDavoid : ∀ y∈D,∀ u∈Ioo (0:ℝ) 1,y≠r u)
    (hα : ∀ t:I,0<t→α t∈D) (hμ : ∀ t,P (μ t)∈D) (hρ : ∀ t:I,t<1→ρ t∈D)
    (hαm : ∀ t:I,0<t→αLift t∈S k)
    (hαEq : ∀ t:I,0<t→Q (αLift t)=α t)
    {q : ℂ} (hq : q∈R'.axisPhase '' Ioo a b)
    (hαPhase : Tendsto (θ∘α.extend) (𝓝[>] (0:ℝ)) (𝓝 (R'.axisPhase x)))
    (hρPhase : Tendsto (θ∘ρ.extend) (𝓝[<] (1:ℝ)) (𝓝 q))
    {D₀ : Set ℂ} (hρD₀ : ∀ t:I,t<1→ρ t∈D₀) :
    ∃ L : ℂ→ℂ,DifferentiableOn ℂ L (S h)∧MapsTo L (S h) (S k)∧
      (∀ z∈S h,Q (L z)=P z)∧L z=zc∧
      ∃ y∈Ioo a b,∃ η : Path (y:ℂ) (L w),R'.axisPhase y=q∧
        ∀ t:I,0<t→η t∈S k∧Q (η t)∈D₀ := by
  have hBase : Q zc=P z := by simpa using hαEq 1 (by norm_num)
  obtain ⟨L,Ld,Lm,Le,Lz⟩ := B.af.lift (S h) (isOpen_S h) (convex_S h) P F.diff
    (fun _ hz=>hZY (F.maps hz)) z z.2 zc zc.2 hBase
  let μP : Path (P z) (P w) := μ.map (continuousOn_iff_continuous_domRestrict.mp F.diff.continuousOn)
  have hμP : ∀ t,μP t∈D := hμ
  obtain ⟨γ,hγ,hγ0,hγ1,hγL,hγM,hγR⟩ := actual_physical_prefix_phase_splice α μP ρ hα hμP hρ
    hαPhase hρPhase
  have hγm (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : γ.extend t∈D := by
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact hγ _ ht
  obtain ⟨β,hβx,hβq,hβP⟩ := actual_coarse_prefix_same_real_side E hK hU hKU hYK hUY
    A B R R' hFib hrc hr0 hr1 hrm hrI hab hb1 hx hrPhase
    γ.continuous_extend.continuousOn (fun t ht=>hD (hγm t ht)) hq hγ0 hγ1
    (fun t ht u hu=>hDavoid _ (hγm t ht) u hu)
  let βP : Path (β.path 0) (β.path 1) := ⟨β.path,rfl,rfl⟩
  have hβ0 : β.path 0=(x:ℂ) := by apply Complex.ext <;> simp [hβx,β.start.2]
  have hβm (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : βP.extend t∈S k := by
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact β.interior _ ht
  have hβphys (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : Q (βP.extend t)=γ.extend t := by
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact hβP _ ht
  let ζ : ℝ→ℂ := αLift.extend
  let ξ : ℝ→ℂ := fun t=>βP.extend (t/4)
  have ζc : Continuous ζ := αLift.continuous_extend
  have ξc : Continuous ξ := βP.continuous_extend.comp (continuous_id.div_const _)
  have ζm : MapsTo ζ (Ioc 0 1) (S k) := by
    intro t ht
    rw [show ζ t=αLift.extend t from rfl,Path.extend_apply _ ⟨ht.1.le,ht.2⟩]
    exact hαm _ ht.1
  have ξm : MapsTo ξ (Ioc 0 1) (S k) := fun t ht=>
    hβm _ ⟨div_pos ht.1 (by norm_num),by linarith [ht.2]⟩
  have hζ : Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝[S k] (x:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [ζ,Path.extend_zero] using ((ζc.continuousAt (x:=(0:ℝ))).tendsto.mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      exact ζm ⟨ht.1,ht.2.le⟩
  have hξ : Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝[S k] (x:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [ξ,Path.extend_zero,βP,hβ0] using ((ξc.continuousAt (x:=(0:ℝ))).tendsto.mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      exact ξm ⟨ht.1,ht.2.le⟩
  have hEq : ∀ t∈Ioc (0:ℝ) 1,Q (ζ t)=Q (ξ t) := by
    intro t ht
    have ht4 : t/4∈Ioo (0:ℝ) 1 := ⟨div_pos ht.1 (by norm_num),by linarith [ht.2]⟩
    rw [show ξ t=βP.extend (t/4) from rfl,hβphys _ ht4,hγL _ (by linarith [ht.2]),
      show 4*(t/4)=t by ring,show ζ t=αLift.extend t from rfl,
      Path.extend_apply _ ⟨ht.1.le,ht.2⟩,Path.extend_apply _ ⟨ht.1.le,ht.2⟩]
    exact hαEq _ ht.1
  have hStart : βP.extend (1/4)=zc := by
    have he := actual_same_lower_lift_all B.af hζ hξ ζc.continuousOn ξc.continuousOn ζm ξm hEq
      1 (by norm_num)
    simpa [ζ,ξ,Path.extend_one] using he.symm
  let m : ℝ→ℂ := fun t=>L (μ.extend (4*t-1))
  let Dc := Icc (1/4:ℝ) (1/2)
  have hμc (t : ℝ) : (μ.extend (4*t-1):ℂ)∈S h := (μ.extend (4*t-1)).2
  have mc : ContinuousOn m Dc :=
    Ld.continuousOn.comp (continuous_subtype_val.comp
      (μ.continuous_extend.comp (by fun_prop : Continuous (fun t:ℝ=>4*t-1)))).continuousOn
      (fun t ht=>hμc t)
  have hm : MapsTo m Dc (S k) := fun t ht=>Lm (hμc t)
  have hβDm : MapsTo βP.extend Dc (S k) := fun t ht=>
    hβm t ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hEqM : ∀ t∈Dc,Q (βP.extend t)=Q (m t) := by
    intro t ht
    rw [hβphys _ ⟨by linarith [ht.1],by linarith [ht.2]⟩,hγM _ ht]
    change μP.extend (4*t-1)=Q (L (μ.extend (4*t-1)))
    rw [Le _ (hμc t)]
    have htt : 4*t-1∈Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    rw [Path.extend_apply _ htt,Path.extend_apply _ htt]
    rfl
  have hBaseM : βP.extend (1/4)=m (1/4) := by
    rw [hStart]
    change (zc:ℂ)=L (μ.extend (4*(1/4:ℝ)-1))
    rw [show 4*(1/4:ℝ)-1=0 by norm_num,Path.extend_zero,Lz]
  have hEndM : βP.extend (1/2)=L w := by
    have he := B.af.uniq isPreconnected_Icc βP.continuous_extend.continuousOn mc hβDm
      hEqM (show (1/4:ℝ)∈Dc by constructor <;> norm_num) hBaseM (1/2)
      (show (1/2:ℝ)∈Dc by constructor <;> norm_num)
    change βP.extend (1/2)=L (μ.extend (4*(1/2:ℝ)-1)) at he
    rwa [show 4*(1/2:ℝ)-1=1 by norm_num,Path.extend_one] at he
  let y := (β.path 1).re
  have hy1 : β.path 1=(y:ℂ) := by apply Complex.ext <;> simp [y,β.finish.2]
  let η₀ : I→ℂ := fun t=>βP.extend (1-(t:ℝ)/2)
  have ηc : Continuous η₀ := βP.continuous_extend.comp (by fun_prop)
  let η : Path (y:ℂ) (L w) :=
    ⟨⟨η₀,ηc⟩,by change βP.extend (1-(0:ℝ)/2)=_;simp [Path.extend_one,hy1],
      by change βP.extend (1-(1:ℝ)/2)=_;rw [show 1-(1:ℝ)/2=1/2 by norm_num,hEndM]⟩
  refine ⟨L,Ld,Lm,Le,Lz,y,β.finish.1,η,hβq,?_⟩
  intro t ht
  let u := 1-(t:ℝ)/2
  have hu : u∈Ioo (0:ℝ) 1 := by dsimp [u];constructor <;> linarith [t.2.2,show (0:ℝ)<t from ht]
  have huL : 1/2≤u := by dsimp [u];linarith [t.2.2]
  refine ⟨hβm u hu,?_⟩
  change Q (βP.extend u)∈D₀
  rw [hβphys u hu,hγR u huL]
  have htime : 2*u-1∈Icc (0:ℝ) 1 := ⟨by linarith,by linarith [hu.2]⟩
  rw [Path.extend_apply _ htime]
  exact hρD₀ _ (by change 2*u-1<1;linarith [hu.2])

end GeneralMultibrot.CanonicalFullContinuum
