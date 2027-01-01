/-
Private general-degree Multibrot. Deck-sensitive same-side
conclusion of an actual lower-to-lower path in a genuine one-hole
AF. Full integer fibers and reflected ordinary chart give finite
real endpoints. A true physical mark ray yields vertical crosscuts
at every smaller height; choosing one above the compact path proves
that the two endpoints are in the same translated marked interval.
-/
module
public import GeneralMultibrot.CanonicalActualOneHoleVerticalCut

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
set_option maxHeartbeats 1800000

/- Exact previous strip-crosscut proof, with the axis-marking
structure's height H independent of the smaller cut height h. -/
theorem actual_marked_vertical_cuts_same_side_any_height {θ P : ℂ→ℂ} {h H : ℝ}
    (hh : 0<h) (R : ReflectedOrdinaryEnd θ P H) {a b : ℝ} (hab : a<b) (hb1 : b<a+1)
    {J K : Set ℝ} (β : ProperIdealPath h 0 0 J K)
    (hx : R.axisPhase (β.path 0).re∈R.axisPhase '' Ioo a b)
    (hy : R.axisPhase (β.path 1).re∈R.axisPhase '' Ioo a b)
    (hCuts : ∀ n : ℤ,∃ A : ProperIdealPath h 0 h univ univ,
      (A.path 0).re=a+n ∧ Injective A.path ∧
      ∀ s∈Ioo (0:I) 1,∀ t∈Ioo (0:I) 1,A.path s≠β.path t) :
    ∃ n : ℤ,(β.path 0).re∈Ioo (a+n) (b+n)∧(β.path 1).re∈Ioo (a+n) (b+n) := by
  obtain ⟨x,hx,he⟩ := hx
  obtain ⟨y,hy,hf⟩ := hy
  obtain ⟨n,hn⟩ := R.axisPhase_fibers.mp he
  obtain ⟨m,hm⟩ := R.axisPhase_fibers.mp hf
  have hxN : (β.path 0).re∈Ioo (a+n) (b+n) := by rw [hn];exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hyM : (β.path 1).re∈Ioo (a+m) (b+m) := by rw [hm];exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  by_cases hnm : n=m
  · exact ⟨n,hxN,hnm.symm ▸ hyM⟩
  exfalso
  rcases lt_or_gt_of_ne hnm with hlt|hlt
  · obtain ⟨A,hA,hi,hD⟩ := hCuts m
    have hn1 : (n:ℝ)+1≤(m:ℝ) := by exact_mod_cast (show n+1≤m by omega)
    obtain ⟨s,hs,t,ht,he⟩ := actual_vertical_cut_blocks_lower_path hh A β hi
      ⟨by rw [hA];linarith [hxN.2],hA ▸ hyM.1⟩
    exact hD s hs t ht he
  · obtain ⟨A,hA,hi,hD⟩ := hCuts n
    have hm1 : (m:ℝ)+1≤(n:ℝ) := by exact_mod_cast (show m+1≤n by omega)
    let βr : ProperIdealPath h 0 0 K J :=
      ⟨⟨β.path∘unitInterval.symm,β.path.continuous.comp unitInterval.continuous_symm⟩,
        fun t ht=>β.interior (unitInterval.symm t) (by change 0<1-(t:ℝ)∧1-(t:ℝ)<1;exact ⟨sub_pos.mpr ht.2,sub_lt_self _ (show (0:ℝ)<(t:ℝ) from ht.1)⟩),
        by simpa using β.finish,by simpa using β.start⟩
    have hr0 : βr.path 0=β.path 1 := by simp [βr]
    have hr1 : βr.path 1=β.path 0 := by simp [βr]
    obtain ⟨s,hs,t,ht,he⟩ := actual_vertical_cut_blocks_lower_path hh A βr hi
      ⟨by rw [hr0,hA];linarith [hyM.2],
        by rw [hr1,hA];exact hxN.1⟩
    have ht' : unitInterval.symm t∈Ioo (0:I) 1 := by
      change 0<1-(t:ℝ)∧1-(t:ℝ)<1
      exact ⟨sub_pos.mpr ht.2,sub_lt_self _ (show (0:ℝ)<(t:ℝ) from ht.1)⟩
    exact hD s hs _ ht' he


/-- A compact proper lower path whose physical image avoids one true
mark ray stays in the same translated interval whenever the endpoints
are both on the indicated ordinary circular side. No assumption of
small path diameter or true physical boundary continuity. -/
theorem actual_one_hole_avoiding_path_same_deck {K U : Set ℂ} {φ θ P : ℂ→ℂ} {h : ℝ}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U)
    (E : ExteriorPair K φ θ) (A : AF (U\K) (𝓝ˢ K) P h)
    (R : ReflectedOrdinaryEnd θ P h)
    (hFib : ∀ z∈S h,∀ w∈S h,P z=P w→∃ n : ℤ,w=z+n)
    {γ : ℝ→ℂ} (hγc : Continuous γ) (hγ0 : γ 0∈K) (hγ1 : γ 1∈frontier U)
    (hγm : MapsTo γ (Ioo 0 1) (U\K)) (hγI : InjOn γ (Ioo 0 1))
    {a b : ℝ} (hab : a<b) (hb1 : b<a+1)
    (hPhase : Tendsto (θ∘γ) (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase a)))
    {J L : Set ℝ} (β : ProperIdealPath h 0 0 J L)
    (hx : R.axisPhase (β.path 0).re∈R.axisPhase '' Ioo a b)
    (hy : R.axisPhase (β.path 1).re∈R.axisPhase '' Ioo a b)
    (hAvoid : ∀ t∈Ioo (0:I) 1,∀ u∈Ioo (0:ℝ) 1,P (β.path t)≠γ u) :
    ∃ n : ℤ,(β.path 0).re∈Ioo (a+n) (b+n)∧(β.path 1).re∈Ioo (a+n) (b+n) := by
  let f : I→ℝ := fun t=>(β.path t).im
  have fc : Continuous f := continuous_im.comp β.path.continuous
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α:=I)) fc.continuousOn
  have hF (s : I) : f s<h := by
    rcases eq_or_lt_of_le s.2.1 with he|he
    · have h0 : s=0 := Subtype.ext he.symm
      rw [h0,show f 0=0 from β.start.2]
      exact A.h_pos
    rcases eq_or_lt_of_le s.2.2 with he'|he'
    · have h1 : s=1 := Subtype.ext he'
      rw [h1,show f 1=0 from β.finish.2]
      exact A.h_pos
    exact (β.interior s ⟨he,he'⟩).2
  let r := (max 0 (f t)+h)/2
  have hmax : max 0 (f t)<h := max_lt A.h_pos (hF t)
  have hr : 0<r := by dsimp [r];linarith [le_max_left 0 (f t),A.h_pos]
  have hrh : r<h := by dsimp [r];linarith
  let β' : ProperIdealPath r 0 0 J L :=
    ⟨β.path,fun s hs=>⟨(β.interior s hs).1,by
      change f s<r
      have hs' : f s≤f t := ht (mem_univ s)
      dsimp [r]
      linarith [le_max_right 0 (f t)]⟩,β.start,β.finish⟩
  refine actual_marked_vertical_cuts_same_side_any_height hr R hab hb1 β' hx hy ?_
  intro n
  obtain ⟨α,hα,hInj,T,hT,hP⟩ := actual_one_hole_vertical_cut hK hU hKU E A R hFib
    hγc hγ0 hγ1 hγm hγI (R.axisPhase_norm a) hPhase hr hrh (R.axisPhase_period a n)
  refine ⟨α,hα,hInj,?_⟩
  intro s hs t ht he
  have hu : (s:ℝ)*T∈Ioo (0:ℝ) 1 :=
    ⟨mul_pos hs.1 hT.1,(mul_le_of_le_one_left hT.1.le hs.2.le).trans_lt hT.2⟩
  exact hAvoid t ht _ hu (by rw [←hP s hs];exact congrArg P he.symm)


/-- Complete an arbitrary actual continued one-hole lift at both
finite real endpoints. These are true ordinary limits of the physical
approaches; their real deck is the deck of the same continued lift. -/
theorem actual_one_hole_path_lift_both_lower {K Y : Set ℂ}
    {φ θ P : ℂ→ℂ} {h : ℝ} {N : Filter ℂ}
    (E : ExteriorPair K φ θ) (hYK : Y⊆Kᶜ) (A : AF Y N P h)
    (R : ReflectedOrdinaryEnd θ P h)
    (hFib : ∀ z∈S h,∀ w∈S h,P z=P w→∃ n : ℤ,w=z+n)
    {γ ζ : ℝ→ℂ} (hγc : ContinuousOn γ (Ioo 0 1))
    (hζc : ContinuousOn ζ (Ioo 0 1)) (hζS : MapsTo ζ (Ioo 0 1) (S h))
    (hζP : ∀ t∈Ioo (0:ℝ) 1,P (ζ t)=γ t)
    {q q' : ℂ} (hq : ‖q‖=1) (hq' : ‖q'‖=1)
    (hPhase : Tendsto (θ∘γ) (𝓝[>] (0:ℝ)) (𝓝 q))
    (hPhase' : Tendsto (θ∘γ) (𝓝[<] (1:ℝ)) (𝓝 q')) :
    ∃ β : ProperIdealPath h 0 0 univ univ,
      R.axisPhase (β.path 0).re=q∧R.axisPhase (β.path 1).re=q'∧
      ∀ t∈Ioo (0:I) 1,β.path t=ζ (t:ℝ)∧P (β.path t)=γ (t:ℝ) := by
  obtain ⟨x,hx,hL⟩ := actual_one_hole_access_lift_lower_limit E hYK A R hFib
    hγc hζc hζS hζP hq hPhase
  let u : ℝ→ℝ := fun t=>1-t
  have uc : Continuous u := continuous_const.sub continuous_id
  have uI : MapsTo u (Ioo (0:ℝ) 1) (Ioo 0 1) := by
    intro t ht
    exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have hgt : Tendsto u (𝓝[>] (0:ℝ)) (𝓝[<] (1:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have ht : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (u 0)) :=
        (uc.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa [u] using ht
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_lt_self _ ht
  have hlt : Tendsto u (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have ht : Tendsto u (𝓝[<] (1:ℝ)) (𝓝 (u 1)) :=
        (uc.continuousAt (x:=(1:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa [u] using ht
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr ht
  obtain ⟨y,hy,hR⟩ := actual_one_hole_access_lift_lower_limit E hYK A R hFib
    (hγc.comp uc.continuousOn uI) (hζc.comp uc.continuousOn uI) (hζS.comp uI)
    (fun t ht=>hζP _ (uI ht)) hq' (hPhase'.comp hgt)
  have hR' : Tendsto ζ (𝓝[<] (1:ℝ)) (𝓝 (y:ℂ)) := by
    have hh := (hR.mono_right nhdsWithin_le_nhds).comp hlt
    refine hh.congr ?_
    intro t
    change ζ (1-(1-t))=ζ t
    congr 1
    ring
  let β₀ := Path.ofContinuousOnIoo (show (0:ℝ)<1 from zero_lt_one)
      hζc (hL.mono_right nhdsWithin_le_nhds) hR'
  have hβ (t : I) (ht : t∈Ioo (0:I) 1) : β₀ t=ζ (t:ℝ) := by
    have he := Path.ofContinuousOnIoo_apply_of_mem_Ioo (show (0:ℝ)<1 from zero_lt_one)
      hζc (hL.mono_right nhdsWithin_le_nhds) hR' ht
    simpa [β₀,AffineMap.lineMap_apply_ring] using he
  let β : ProperIdealPath h 0 0 univ univ :=
    ⟨β₀.toContinuousMap,fun t ht=>by rw [show β₀.toContinuousMap t=β₀ t from rfl,hβ t ht];exact hζS ht,
      ⟨mem_univ _,by simp [β₀.source]⟩,⟨mem_univ _,by simp [β₀.target]⟩⟩
  refine ⟨β,?_,?_,?_⟩
  · change R.axisPhase (β₀ 0).re=q
    simpa [β₀.source] using hx
  · change R.axisPhase (β₀ 1).re=q'
    simpa [β₀.target] using hy
  · intro t ht
    exact ⟨hβ t ht,(congrArg P (hβ t ht)).trans (hζP _ ht)⟩

/-- Existence of the full actual marked lower-to-lower path for
an arbitrary physical path with both ordinary endpoint limits. -/
theorem actual_one_hole_path_from_physical {K Y : Set ℂ} {φ θ P : ℂ→ℂ}
    {h : ℝ} {N : Filter ℂ}
    (hY : IsOpen Y) (E : ExteriorPair K φ θ) (hYK : Y⊆Kᶜ) (A : AF Y N P h)
    (R : ReflectedOrdinaryEnd θ P h)
    (hFib : ∀ z∈S h,∀ w∈S h,P z=P w→∃ n : ℤ,w=z+n)
    {γ : ℝ→ℂ} (hγc : ContinuousOn γ (Ioo 0 1)) (hγY : MapsTo γ (Ioo 0 1) Y)
    {q q' : ℂ} (hq : ‖q‖=1) (hq' : ‖q'‖=1)
    (hPhase : Tendsto (θ∘γ) (𝓝[>] (0:ℝ)) (𝓝 q))
    (hPhase' : Tendsto (θ∘γ) (𝓝[<] (1:ℝ)) (𝓝 q')) :
    ∃ β : ProperIdealPath h 0 0 univ univ,
      R.axisPhase (β.path 0).re=q∧R.axisPhase (β.path 1).re=q'∧
      ∀ t∈Ioo (0:I) 1,P (β.path t)=γ (t:ℝ) := by
  obtain ⟨ζ,hζc,hζS,hζP⟩ := actual_AF_open_access_lift hY A hγc hγY
  obtain ⟨β,h0,h1,hβ⟩ := actual_one_hole_path_lift_both_lower E hYK A R hFib
    hγc hζc hζS hζP hq hq' hPhase hPhase'
  exact ⟨β,h0,h1,fun t ht=>(hβ t ht).2⟩

end GeneralMultibrot.CanonicalFullContinuum
