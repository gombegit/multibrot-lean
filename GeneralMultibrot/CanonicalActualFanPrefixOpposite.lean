/-
Private general-degree Multibrot. AL6.3 physical fan-prefix assembly, opposite orientation. The genuine tip-hop is reversed in the same strip (no anti-holomorphic map is introduced).
From the actual original fine hop and exact coarse lifted original
path, genuine marked cusp ray and fan cap D, construct an avoiding
coarse proper start on the original real coarse side and join it to
the actual new fine fan-hop at its true tip-ray intersection. The
fine-to-coarse lift is fixed by the original actual positive prefix.
No polygon approximation, local connectivity, or assumed deck label.
-/
module
public import GeneralMultibrot.CanonicalActualFanPrefixComplete

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalDeckStrip
set_option maxHeartbeats 2200000

/-- The actual initial fan hop, including its genuine avoiding
coarse-side prefix ending at the EXACT lifted tip intersection.
The fan cap can be obtained with all forbidden vertical/coarse rays
by actual_fan_avoid_finite_traces, the actual small O by
actual_small_simply_connected_neighborhood, and the actual ray
cut by actual_landed_ray_first_exit. Here the precise old/fine
physical mark incidences are explicit inputs. -/
theorem actual_AL_marked_fan_prefix_opposite {K A O Y Z D : Set ℂ}
    {φ θ ψ ξ P Q : ℂ→ℂ} {h k : ℝ}
    (E : ExteriorPair K φ θ) (E' : ExteriorPair A ψ ξ)
    (hK : IsCompact K) (hKn : K.Nonempty) (hA : IsCompact A) (hKA : K⊆A)
    (hO : IsOpen O) (hOs : IsSimplyConnected O) (hOb : Bornology.IsBounded O) (hAO : A⊆O)
    (hYK : Y⊆Kᶜ) (hOY : O\K⊆Y) (hZA : Z⊆Aᶜ) (hZY : Z⊆Y)
    (B : UniversalEnd Y (𝓝ˢ K) θ Q k) (R' : ReflectedOrdinaryEnd θ Q k)
    (F : AF Z (𝓝ˢ A) P h) (R : ReflectedOrdinaryEnd ξ P h)
    {r tip : ℝ→ℂ} (hrc : Continuous r) (hr0 : r 0∈K) (hr1 : r 1∈frontier O)
    (hrm : MapsTo r (Ioo 0 1) (O\K)) (hrI : InjOn r (Ioo 0 1))
    (hrout : ∀ t∈Ioc 0 1,r t∈Aᶜ)
    {a b x : ℝ} (hab : a<b) (hb1 : b<a+1) (hx : x∈Ioo a b)
    (hrPhase : Tendsto (θ∘r) (𝓝[>] (0:ℝ)) (𝓝 (R'.axisPhase a)))
    {qR : ℂ} (hqR : ‖qR‖=1) (hrFine : Tendsto (ξ∘r) (𝓝[>] (0:ℝ)) (𝓝 qR))
    {aF xF bF : ℝ} (haF : aF<xF) (hbF : xF<bF)
    (hInterval : ∀ v∈Ioo xF bF,R.axisPhase v≠qR)
    (htip : Continuous tip) (htipE : ∀ t>0,tip t∈Aᶜ)
    (htipFine : Tendsto (ξ∘tip) (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase xF)))
    {q : ℂ} (hq : q∈R'.axisPhase '' Ioo a b)
    (htipCoarse : Tendsto (θ∘tip) (𝓝[>] (0:ℝ)) (𝓝 q))
    {ε : ℝ} (hε : 0<ε) (hCap : φ '' (ball q ε\closedBall (0:ℂ) 1)⊆D)
    (hD : D⊆(O\K)\(r '' Icc 0 1))
    {J L : Set ℝ} (αF : ProperIdealPath h 0 0 J L)
    (hαF0 : (αF.path 0).re∈Ioo xF bF)
    (old : C(I,ℂ)) (coarse : C(I,ℂ))
    (hcoarse0 : coarse 0=(x:ℂ))
    (hcoarseM : ∀ t∈Ioo (0:I) 1,coarse t∈S k)
    (hOldFine : ∀ t∈Ioo (0:I) 1,old t=P (αF.path t))
    (hOldCoarse : ∀ t∈Ioo (0:I) 1,Q (coarse t)=old t) :
    ∃ T : ℂ→ℂ,DifferentiableOn ℂ T (S h)∧MapsTo T (S h) (S k)∧
      (∀ z∈S h,Q (T z)=P z)∧
      (∃ v∈Ioo (0:I) 1,T (αF.path v)=coarse v)∧
      ∃ β : ProperIdealPath h 0 0 (Ioo xF bF) (Ioo aF xF),
        (∀ t∈Ioo (0:I) 1,P (β.path t)∈D)∧
        ∃ t∈Ioo (0:I) 1,∃ y∈Ioo a b,∃ η : Path (y:ℂ) (T (β.path t)),
          R'.axisPhase y=q∧∀ s:I,0<s→η s∈S k∧Q (η s)∈D := by
  have hKO := hKA.trans hAO
  obtain ⟨V,j,U,hFib,⟨R₀⟩⟩ := actual_one_hole_universal_end E hK hKn hO hOs hOb hKO
  obtain ⟨s,hs,γ,hγc,hγE,hγFine,hγCoarse,hγP,hγD⟩ :=
    actual_short_tip_ray_in_cap E E' hKA htip htipE htipFine htipCoarse hε hCap
  have hqN : ‖q‖=1 := by obtain ⟨y,hy,rfl⟩ := hq;exact R'.axisPhase_norm y
  obtain ⟨β₀,hβ₀,t₀,ht₀,u,hu,hHit₀⟩ := actual_marked_fan_hop_bounded_time E E' hKA hZA F R
    haF hbF hqN hγc hγE hγFine hγCoarse hε hCap
  have revI(v:I)(hv:v∈Ioo (0:I) 1):unitInterval.symm v∈Ioo (0:I) 1:=by
    change 0<1-(v:ℝ)∧1-(v:ℝ)<1
    exact ⟨sub_pos.mpr hv.2,sub_lt_self _ hv.1⟩
  let β:ProperIdealPath h 0 0 (Ioo xF bF) (Ioo aF xF):=
    ⟨⟨β₀.path∘unitInterval.symm,β₀.path.continuous.comp unitInterval.continuous_symm⟩,
      fun v hv=>β₀.interior _ (revI v hv),by simpa using β₀.finish,by simpa using β₀.start⟩
  have hβ:∀v∈Ioo (0:I) 1,P (β.path v)∈D:=fun v hv=>hβ₀ _ (revI v hv)
  let t:=unitInterval.symm t₀
  have ht:t∈Ioo (0:I) 1:=revI t₀ ht₀
  have hHit:P (β.path t)=ψ (γ u):=by
    change P (β₀.path (unitInterval.symm (unitInterval.symm t₀)))=ψ (γ u)
    simpa using hHit₀
  have hβ0 := β.start.1
  let l := (xF+min (αF.path 0).re (β.path 0).re)/2
  let m := (bF+max (αF.path 0).re (β.path 0).re)/2
  have hmin : xF<min (αF.path 0).re (β.path 0).re := lt_min hαF0.1 hβ0.1
  have hmax : max (αF.path 0).re (β.path 0).re<bF := max_lt hαF0.2 hβ0.2
  have hαI : (αF.path 0).re∈Ioo l m := by
    dsimp [l,m]
    exact ⟨by linarith [min_le_left (αF.path 0).re (β.path 0).re],
      by linarith [le_max_left (αF.path 0).re (β.path 0).re]⟩
  have hβI : (β.path 0).re∈Ioo l m := by
    dsimp [l,m]
    exact ⟨by linarith [min_le_right (αF.path 0).re (β.path 0).re],
      by linarith [le_max_right (αF.path 0).re (β.path 0).re]⟩
  have hSub : Icc l m⊆Ioo xF bF := by
    intro z hz
    exact ⟨(show xF<l by dsimp [l];linarith).trans_le hz.1,
      hz.2.trans_lt (show m<bF by dsimp [m];linarith)⟩
  obtain ⟨τ,hτ,hRect⟩ := actual_low_rectangle_avoids_landed_trace E' hA hO hAO hZA F R
    hrc (hKA hr0) hrout hqR hrFine (fun z hz=>hInterval z (hSub hz))
  let G : Set ℂ := (O\K)\(r '' Icc 0 1)
  have hRect' : ∀ z∈S h,z∈lowRect l m τ→P z∈G := by
    intro z hz hz'
    have he := hRect z hz hz'
    exact ⟨⟨he.1.1,fun hh=>he.1.2 (hKA hh)⟩,he.2⟩
  obtain ⟨v,hv,hPre⟩ := actual_truncate_lower_path_low_rect αF hτ hαI
  let z : S h := ⟨αF.path v,αF.interior v hv⟩
  let w : S h := ⟨β.path t,β.interior t ht⟩
  have hz : (z:ℂ)∈lowRect l m τ := hPre v ⟨hv.1,le_rfl⟩
  obtain ⟨μ,hμ⟩ := actual_fan_prefix_middle F β (fun s hs=>hD (hβ s hs)) hτ hz hβI hRect' ht
  let αP : Path (old 0) (old 1) := ⟨old,rfl,rfl⟩
  let δP : Path (coarse 0) (coarse 1) := ⟨coarse,rfl,rfl⟩
  let zc : S k := ⟨coarse v,hcoarseM v hv⟩
  let α : Path (old 0) (P z) := (αP.subpath 0 v).cast rfl ((hOldFine v hv).symm)
  let αLift : Path (x:ℂ) (zc:ℂ) := (δP.subpath 0 v).cast hcoarse0.symm rfl
  have hvI (t : I) (ht : 0<t) : Icc.convexComb (0:I) v t∈Ioc (0:I) v := by
    change 0<((Icc.convexComb (0:I) v t:I):ℝ)∧((Icc.convexComb (0:I) v t:I):ℝ)≤(v:ℝ)
    rw [Icc.coe_convexComb]
    rw [show ((0:I):ℝ)=0 from rfl,mul_zero,zero_add]
    exact ⟨mul_pos ht hv.1,mul_le_of_le_one_left v.2.1 t.2.2⟩
  have hvI' (t : I) (ht : 0<t) : Icc.convexComb (0:I) v t∈Ioo (0:I) 1 :=
    ⟨(hvI t ht).1,(hvI t ht).2.trans_lt hv.2⟩
  have hα (t : I) (ht : 0<t) : α t∈G := by
    change old (Icc.convexComb (0:I) v t)∈G
    rw [hOldFine _ (hvI' t ht)]
    exact hRect' _ (αF.interior _ (hvI' t ht)) (hPre _ (hvI t ht))
  have hαm (t : I) (ht : 0<t) : αLift t∈S k := hcoarseM _ (hvI' t ht)
  have hαEq (t : I) (ht : 0<t) : Q (αLift t)=α t := hOldCoarse _ (hvI' t ht)
  have hαL : Tendsto αLift.extend (𝓝[>] (0:ℝ)) (𝓝[S k] (x:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [Path.extend_zero] using ((αLift.continuous_extend.continuousAt (x:=(0:ℝ))).tendsto.mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with z hz
      rw [Path.extend_apply _ ⟨hz.1.le,hz.2.le⟩]
      exact hαm _ hz.1
  have hαPhase : Tendsto (θ∘α.extend) (𝓝[>] (0:ℝ)) (𝓝 (R'.axisPhase x)) := by
    refine ((actual_reflected_general_phase R' x).comp hαL).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with z hz
    change θ (Q (αLift.extend z))=θ (α.extend z)
    rw [Path.extend_apply _ ⟨hz.1.le,hz.2.le⟩,Path.extend_apply _ ⟨hz.1.le,hz.2.le⟩,
      hαEq _ hz.1]
  have hTipD (r : ℝ) (hr : r∈Ioc (0:ℝ) s) : tip r∈D := by
    have h := hγD (r/s) ⟨div_pos hr.1 hs,(div_le_one hs).mpr hr.2⟩
    rwa [show s*(r/s)=r by field_simp] at h
  have hHit' : P w=tip (s*u) := hHit.trans (hγP u hu.1)
  obtain ⟨ρ,hρ,hρPhase⟩ := actual_reverse_tip_ray_tail htip hs hTipD htipCoarse
    (show s*u∈Ioc (0:ℝ) s from ⟨mul_pos hs hu.1,mul_le_of_le_one_right hs.le hu.2⟩)
  let ρ' : Path (P w) (tip 0) := ρ.cast hHit' rfl
  have hρ' : ∀ t:I,t<1→ρ' t∈G := fun t ht=>hD (hρ t ht)
  have hρD : ∀ t:I,t<1→ρ' t∈D := hρ
  have hρPhase' : Tendsto (θ∘ρ'.extend) (𝓝[<] (1:ℝ)) (𝓝 q) := by
    refine hρPhase.congr ?_
    intro t
    rfl
  obtain ⟨T,Td,Tm,Te,Tz,y,hy,η,hyq,hη⟩ := actual_AL_avoiding_prefix_deck (D:=G) (D₀:=D)
    E hK hO hKO hYK hOY hZY U B R₀ R' F hFib hrc hr0 hr1 hrm hrI hab hb1 hx hrPhase
    α αLift μ ρ' (hD:=sdiff_subset) (hDavoid:=fun z hz u hu he=>hz.2
      ⟨u,⟨hu.1.le,hu.2.le⟩,he.symm⟩) hα hμ hρ' hαm hαEq hq hαPhase hρPhase' hρD
  exact ⟨T,Td,Tm,Te,⟨v,hv,Tz⟩,β,hβ,t,ht,y,hy,η,hyq,hη⟩

end GeneralMultibrot.CanonicalFullContinuum
