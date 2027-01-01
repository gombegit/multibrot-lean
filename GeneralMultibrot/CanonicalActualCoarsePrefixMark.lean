/-
Private general-degree Multibrot. Exact coarse peripheral deck of a
physical avoiding prefix through a small one-hole neighborhood. The
ordinary inclusion lift is genuine and monotone, so it transfers the
same-translate obstruction from real vertical cuts to the true coarse
AF. Align its starting real mark with the original coarse path, not
merely its circular phase. This is the AL6.3 fan-prefix endpoint
compatibility, conditional only on an actual physical avoiding prefix.
-/
module
public import GeneralMultibrot.CanonicalActualSmallOneHoleDomain
public import GeneralMultibrot.CanonicalActualCoarsePieceReplacement

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalDeckStrip
set_option maxHeartbeats 1800000

lemma actual_lower_strip_radial_tendsto {h : ℝ} (hh : 0<h) (x : ℝ) :
    Tendsto (fun t:ℝ=>(x:ℂ)+(t:ℂ)*Complex.I) (𝓝[>] (0:ℝ)) (𝓝[S h] (x:ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hc : Continuous (fun t:ℝ=>(x:ℂ)+(t:ℂ)*Complex.I) := by fun_prop
    have ht : Tendsto (fun t:ℝ=>(x:ℂ)+(t:ℂ)*Complex.I) (𝓝[>] (0:ℝ))
        (𝓝 ((x:ℂ)+(0:ℂ)*Complex.I)) := hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using ht
  · filter_upwards [Ioo_mem_nhdsGT hh] with t ht
    simpa [S] using ht

/-- The genuine monotone near-identity inclusion of an actual
one-hole end into an actual larger end transports exact ordinary
phases, not just an abstract choice of cyclic order. -/
theorem actual_coarse_inclusion_marked_lift {K U Y : Set ℂ} {φ θ P Q : ℂ→ℂ} {h k : ℝ}
    (E : ExteriorPair K φ θ) (hU : IsOpen U) (hKU : K⊆U) (hYK : Y⊆Kᶜ)
    (hUY : U\K⊆Y)
    (A : UniversalEnd (U\K) (𝓝ˢ K) θ P h) (B : UniversalEnd Y (𝓝ˢ K) θ Q k)
    (R : ReflectedOrdinaryEnd θ P h) (R' : ReflectedOrdinaryEnd θ Q k) :
    ∃ T : ℂ→ℂ,∃ b : ℝ→ℝ,DifferentiableOn ℂ T (S h)∧MapsTo T (S h) (S k)∧
      (∀ z∈S h,Q (T z)=P z)∧Continuous b∧StrictMono b∧Surjective b∧
      (∀ x,b (x+1)=b x+1)∧
      (∀ x : ℝ,Tendsto T (𝓝[S h] (x:ℂ)) (𝓝 (b x:ℂ)))∧
      ∀ x,R'.axisPhase (b x)=R.axisPhase x := by
  obtain ⟨T,Td,Tm,Te,_,b,b',κ,κc,κm,κs,_,κp,Tl,pl,ql⟩ :=
    actual_ordinary_marked_lift E (show (U\K)⊆Kᶜ from fun _ hz=>hz.2) hYK
      A B (J:=id) differentiableOn_id hUY (hU.mem_nhdsSet.mpr hKU) (fun _ _=>rfl)
  refine ⟨T,κ,Td,Tm,Te,κc,κm,κs,κp,Tl,?_⟩
  intro x
  have hR := (actual_reflected_general_phase R x).comp (actual_lower_strip_radial_tendsto A.af.h_pos x)
  have hT : Tendsto T (𝓝[S h] (x:ℂ)) (𝓝[S k] (κ x:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨Tl x,eventually_mem_nhdsWithin.mono fun _ hz=>Tm hz⟩
  have hR' := ((actual_reflected_general_phase R' (κ x)).comp hT).comp
    (actual_lower_strip_radial_tendsto A.af.h_pos x)
  have he : Tendsto ((θ∘P)∘fun t:ℝ=>(x:ℂ)+(t:ℂ)*Complex.I) (𝓝[>] (0:ℝ)) (𝓝 (R'.axisPhase (κ x))) := by
    refine hR'.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT A.af.h_pos] with t ht
    have hz : (x:ℂ)+(t:ℂ)*Complex.I∈S h := by simpa [S] using ht
    change θ (Q (T ((x:ℂ)+(t:ℂ)*Complex.I)))=θ (P ((x:ℂ)+(t:ℂ)*Complex.I))
    rw [Te _ hz];rfl
  exact tendsto_nhds_unique he hR

/-- Every normalized lifted ordinary side transports through the
actual near-identity inclusion, including all integer turns. -/
lemma actual_marked_inclusion_add_int {b : ℝ→ℝ} (hb : ∀ x,b (x+1)=b x+1)
    (x : ℝ) (n : ℤ) : b (x+n)=b x+n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show x+((n:ℝ)+1)=x+(n:ℝ)+1 by ring,hb,ih]
    ring
  | pred n ih =>
    have he := hb (x+(-n-1:ℤ))
    push_cast at he ih ⊢
    rw [show x+(-(n:ℝ)-1)+1=x+(-(n:ℝ)) by ring,ih] at he
    linarith

/-- An actual physical prefix in the local one-hole neighborhood is
represented in the exact original coarse real side if both endpoint
ordinary directions belong to that side and it avoids the actual
boundary mark ray. The old starting real coordinate x fixes the
coarse lifted class. The result has genuine projection equality at
every interior time. -/
theorem actual_coarse_prefix_same_real_side {K U Y : Set ℂ} {φ θ P Q : ℂ→ℂ} {h k : ℝ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U)
    (hYK : Y⊆Kᶜ) (hUY : U\K⊆Y)
    (A : UniversalEnd (U\K) (𝓝ˢ K) θ P h) (B : UniversalEnd Y (𝓝ˢ K) θ Q k)
    (R : ReflectedOrdinaryEnd θ P h) (R' : ReflectedOrdinaryEnd θ Q k)
    (hFib : ∀ z∈S h,∀ w∈S h,P z=P w→∃ n : ℤ,w=z+n)
    {r : ℝ→ℂ} (hrc : Continuous r) (hr0 : r 0∈K) (hr1 : r 1∈frontier U)
    (hrm : MapsTo r (Ioo 0 1) (U\K)) (hrI : InjOn r (Ioo 0 1))
    {a b x : ℝ} (hab : a<b) (hb1 : b<a+1) (hx : x∈Ioo a b)
    (hrPhase : Tendsto (θ∘r) (𝓝[>] (0:ℝ)) (𝓝 (R'.axisPhase a)))
    {γ : ℝ→ℂ} (hγc : ContinuousOn γ (Ioo 0 1)) (hγm : MapsTo γ (Ioo 0 1) (U\K))
    {q : ℂ} (hq : q∈R'.axisPhase '' Ioo a b)
    (hγ0 : Tendsto (θ∘γ) (𝓝[>] (0:ℝ)) (𝓝 (R'.axisPhase x)))
    (hγ1 : Tendsto (θ∘γ) (𝓝[<] (1:ℝ)) (𝓝 q))
    (hAvoid : ∀ t∈Ioo (0:ℝ) 1,∀ u∈Ioo (0:ℝ) 1,γ t≠r u) :
    ∃ β : ProperIdealPath k 0 0 (Ioo a b) (Ioo a b),
      (β.path 0).re=x∧R'.axisPhase (β.path 1).re=q∧
      ∀ t∈Ioo (0:I) 1,Q (β.path t)=γ (t:ℝ) := by
  obtain ⟨T,κ,Td,Tm,Te,κc,κm,κs,κp,Tl,hPhase⟩ :=
    actual_coarse_inclusion_marked_lift E hU hKU hYK hUY A B R R'
  obtain ⟨a₀,ha₀⟩ := κs a
  obtain ⟨b₀,hb₀⟩ := κs b
  have ha₀b₀ : a₀<b₀ := κm.lt_iff_lt.mp (ha₀.symm ▸ hb₀.symm ▸ hab)
  have hb₀1 : b₀<a₀+1 := κm.lt_iff_lt.mp (by rw [hb₀,κp,ha₀];exact hb1)
  have hqN : ‖q‖=1 := by obtain ⟨y,hy,rfl⟩ := hq;exact R'.axisPhase_norm y
  obtain ⟨β,hβ0,hβ1,hβP⟩ := actual_one_hole_path_from_physical
    (hU.sdiff hK.isClosed) E (show (U\K)⊆Kᶜ from fun _ hz=>hz.2) A.af R hFib
    hγc hγm (R'.axisPhase_norm x) hqN hγ0 hγ1
  have hx' : R.axisPhase (β.path 0).re∈R.axisPhase '' Ioo a₀ b₀ := by
    obtain ⟨s,hs⟩ := κs x
    refine ⟨s,⟨κm.lt_iff_lt.mp (by rw [ha₀,hs];exact hx.1),
      κm.lt_iff_lt.mp (by rw [hs,hb₀];exact hx.2)⟩,?_⟩
    rw [←hPhase,hs,hβ0]
  have hy' : R.axisPhase (β.path 1).re∈R.axisPhase '' Ioo a₀ b₀ := by
    obtain ⟨y,hy,he⟩ := hq
    obtain ⟨s,hs⟩ := κs y
    refine ⟨s,⟨κm.lt_iff_lt.mp (by rw [ha₀,hs];exact hy.1),
      κm.lt_iff_lt.mp (by rw [hs,hb₀];exact hy.2)⟩,?_⟩
    rw [←hPhase,hs,hβ1,he]
  have hrPhase' : Tendsto (θ∘r) (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase a₀)) := by
    rw [←hPhase,ha₀]
    exact hrPhase
  obtain ⟨n,hn₀,hn₁⟩ := actual_one_hole_avoiding_path_same_deck hK hU hKU E A.af R
    hFib hrc hr0 hr1 hrm hrI ha₀b₀ hb₀1 hrPhase' β hx' hy' (fun t ht u hu=>hβP t ht ▸ hAvoid _ ht u hu)
  have hm (z : ℝ) (hz : z∈Ioo (a₀+n) (b₀+n)) : κ z∈Ioo (a+n) (b+n) := by
    refine ⟨?_,?_⟩
    · have hh := κm hz.1
      rwa [actual_marked_inclusion_add_int κp,ha₀] at hh
    · have hh := κm hz.2
      rwa [actual_marked_inclusion_add_int κp,hb₀] at hh
  have hxDeck : κ (β.path 0).re=x+n := by
    obtain ⟨m,hm'⟩ := R'.axisPhase_fibers.mp
      (show R'.axisPhase x=R'.axisPhase (κ (β.path 0).re) by rw [hPhase,hβ0])
    have hmn : m=n := by
      have hh := hm _ hn₀
      rw [hm'] at hh
      by_contra hne
      rcases lt_or_gt_of_ne hne with h|h
      · have h' : (m:ℝ)+1≤(n:ℝ) := by exact_mod_cast (show m+1≤n by omega)
        linarith [hh.1,hx.2]
      · have h' : (n:ℝ)+1≤(m:ℝ) := by exact_mod_cast (show n+1≤m by omega)
        linarith [hh.2,hx.1]
    simpa [hmn] using hm'
  let v : ℝ→I := projIcc (0:ℝ) 1 zero_le_one
  let u : ℝ→ℂ := β.path∘v
  have uc : Continuous u := β.path.continuous.comp continuous_projIcc
  have u0 : u 0=((β.path 0).re:ℂ) := by
    change β.path (v 0)=_
    rw [show v 0=(0:I) from projIcc_of_mem _ (by norm_num)]
    apply Complex.ext <;> simp [β.start.2]
  have u1 : u 1=((β.path 1).re:ℂ) := by
    change β.path (v 1)=_
    rw [show v 1=(1:I) from projIcc_of_mem _ (by norm_num)]
    apply Complex.ext <;> simp [β.finish.2]
  have um : MapsTo u (Ioo 0 1) (S h) := fun t ht=>β.interior (v t) (by
    change 0<(v t:ℝ)∧(v t:ℝ)<1
    rw [show v t=(⟨t,ht.1.le,ht.2.le⟩:I) from projIcc_of_mem _ ⟨ht.1.le,ht.2.le⟩]
    exact ht)
  let w : ℝ→ℂ := fun t=>T (u t)-(n:ℂ)
  have wc : ContinuousOn w (Ioo 0 1) :=
    (Td.continuousOn.comp uc.continuousOn um).sub continuousOn_const
  have wu0 : Tendsto u (𝓝[>] (0:ℝ)) (𝓝[S h] ((β.path 0).re:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [u0] using ((uc.continuousAt (x:=(0:ℝ))).tendsto.mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      exact um ht
  have wu1 : Tendsto u (𝓝[<] (1:ℝ)) (𝓝[S h] ((β.path 1).re:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [u1] using ((uc.continuousAt (x:=(1:ℝ))).tendsto.mono_left
        (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds))
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
      exact um ht
  have w0 : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)) := by
    have hh := ((Tl _).comp wu0).sub_const (n:ℂ)
    simpa [w,hxDeck] using hh
  let y := κ (β.path 1).re-(n:ℝ)
  have w1 : Tendsto w (𝓝[<] (1:ℝ)) (𝓝 (y:ℂ)) := by
    have hh := ((Tl _).comp wu1).sub_const (n:ℂ)
    simpa [w,y] using hh
  have wy : y∈Ioo a b := by
    have hh := hm _ hn₁
    exact ⟨by dsimp [y];linarith [hh.1],by dsimp [y];linarith [hh.2]⟩
  have hyPhase : R'.axisPhase y=q := by
    dsimp [y]
    have he := R'.axisPhase_period (κ (β.path 1).re) (-n)
    rw [Int.cast_neg] at he
    rw [sub_eq_add_neg,he,hPhase,hβ1]
  let β₀ := Path.ofContinuousOnIoo (show (0:ℝ)<1 from one_pos) wc w0 w1
  have hBt (t : I) (ht : t∈Ioo (0:I) 1) : β₀ t=w (t:ℝ) := by
    have he := Path.ofContinuousOnIoo_apply_of_mem_Ioo (show (0:ℝ)<1 from one_pos) wc w0 w1 ht
    simpa [β₀,AffineMap.lineMap_apply_ring] using he
  have hBint (t : I) (ht : t∈Ioo (0:I) 1) : β₀ t∈S k := by
    rw [hBt t ht]
    change T (u (t:ℝ))-(n:ℂ)∈S k
    simpa [S,sub_im] using Tm (um ht)
  let β' : ProperIdealPath k 0 0 (Ioo a b) (Ioo a b) :=
    ⟨β₀.toContinuousMap,hBint,⟨by simpa [β₀.source] using hx,by simp [β₀.source]⟩,
      ⟨by simpa [β₀.target] using wy,by simp [β₀.target]⟩⟩
  refine ⟨β',by simp [β',β₀.source],by simpa [β',β₀.target] using hyPhase,?_⟩
  intro t ht
  change Q (β₀ t)=γ (t:ℝ)
  rw [hBt t ht]
  change Q (T (u (t:ℝ))-(n:ℂ))=_
  rw [sub_eq_add_neg,←Int.cast_neg,B.af.per (Tm (um ht)) (-n),Te _ (um ht)]
  have hu : u (t:ℝ)=β.path t := by
    change β.path (v (t:ℝ))=β.path t
    rw [show v (t:ℝ)=t from projIcc_of_mem _ t.2]
  rw [hu,hβP t ht]

end GeneralMultibrot.CanonicalFullContinuum
