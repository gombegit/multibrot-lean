/-
Private general-degree Multibrot. Actual physical fine contact gap
has a genuine marked proper-ideal lift on its entire interval:
pin both endpoint ordinary phases independently by genuine AF
initial tails, compare these through one actual universal covering
equivalence, then the existing dichotomy yields either a lower
deck translation on the same flower or the exact nontrivial far
ideal interval. No boundary local connectivity, no path-class
invented from symbolic marks.
-/
module
public import GeneralMultibrot.CanonicalActualGapOrdinaryLift
public import GeneralMultibrot.CanonicalCrossSurfaceFarMarking

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
set_option maxHeartbeats 1800000

/-- Actual real open strip path with finite ideal endpoint limits
admits its genuine proper completion, retaining every positive
physical coordinate. -/
theorem actual_complete_strip_path {h e f : ℝ} {ζ : ℝ→ℂ} {x y : ℂ}
    (hc : ContinuousOn ζ (Ioo 0 1)) (hm : MapsTo ζ (Ioo 0 1) (S h))
    (hL : Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝 x))
    (hR : Tendsto ζ (𝓝[<] (1:ℝ)) (𝓝 y))
    (hx : x.im=e) (hy : y.im=f) :
    ∃ β : ProperIdealPath h e f univ univ,β.path 0=x∧β.path 1=y∧
      ∀ t∈Ioo (0:I) 1,β.path t=ζ (t:ℝ) := by
  let p := Path.ofContinuousOnIoo one_pos hc hL hR
  have hp (t : I) (ht : t∈Ioo (0:I) 1) : p t=ζ (t:ℝ) := by
    have he := Path.ofContinuousOnIoo_apply_of_mem_Ioo (show (0:ℝ)<1 from one_pos) hc hL hR ht
    simpa [p,AffineMap.lineMap_apply_ring] using he
  let β : ProperIdealPath h e f univ univ :=
    ⟨p.toContinuousMap,fun t ht=>by change p t∈S h;rw [hp t ht];exact hm ht,
      ⟨mem_univ _,by simpa [p.source] using hx⟩,⟨mem_univ _,by simpa [p.target] using hy⟩⟩
  exact ⟨β,p.source,p.target,hp⟩

/-- Both actual fine end covers admit a continued lift of the same
physical gap; the true universal-cover transition is chosen by one
shared physical interior point and hence agrees through the whole
open interval. -/
theorem actual_fine_gap_two_lifts {ι : Type*} {K : ι→Set ℂ} {Y : Set ℂ}
    {φ θ P : ι→ℂ→ℂ} {h : ι→ℝ} {N : ι→Filter ℂ}
    (H : Sys Y N P h) (hY : IsOpen Y) (E : ∀ i,ExteriorPair (K i) (φ i) (θ i))
    (hYK : ∀ i,Y⊆(K i)ᶜ) (R : ∀ i,ReflectedOrdinaryEnd (θ i) (P i) (h i))
    {i j : ι} (x y : ℝ) {γ : ℝ→ℂ}
    (hc : ContinuousOn γ (Ioo 0 1)) (hm : MapsTo γ (Ioo 0 1) Y)
    (hPhase : Tendsto (θ i∘γ) (𝓝[>] (0:ℝ)) (𝓝 ((R i).axisPhase x)))
    (hPhase' : Tendsto (θ j∘γ) (𝓝[<] (1:ℝ)) (𝓝 ((R j).axisPhase y))) :
    ∃ ζ ξ : ℝ→ℂ,ContinuousOn ζ (Ioo 0 1)∧ContinuousOn ξ (Ioo 0 1)∧
      MapsTo ζ (Ioo 0 1) (S (h i))∧MapsTo ξ (Ioo 0 1) (S (h j))∧
      (∀ t∈Ioo (0:ℝ) 1,P i (ζ t)=γ t)∧(∀ t∈Ioo (0:ℝ) 1,P j (ξ t)=γ t)∧
      Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝[S (h i)] (x:ℂ))∧
      Tendsto ξ (𝓝[<] (1:ℝ)) (𝓝[S (h j)] (y:ℂ))∧
      ∃ T T',Lift (P i) (P j) (h i) (h j) T T'∧
        ∀ t∈Ioo (0:ℝ) 1,T (ζ t)=ξ t := by
  obtain ⟨ζ,ζc,ζm,ζP,ζL⟩ := actual_fine_gap_lift_from_ordinary_mark
    (E i) hY (hYK i) (H.af i) (R i) x hc hm hPhase
  let a : ℝ→ℝ := fun t=>1-t
  have ac : Continuous a := continuous_const.sub continuous_id
  have am : MapsTo a (Ioo (0:ℝ) 1) (Ioo 0 1) := fun t ht=>
    ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have a0 : Tendsto a (𝓝[>] (0:ℝ)) (𝓝[<] (1:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have ht : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 (a 0)) := ac.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa [a] using ht
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_lt_self _ ht
  have a1 : Tendsto a (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have ht : Tendsto a (𝓝[<] (1:ℝ)) (𝓝 (a 1)) := ac.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa [a] using ht
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr ht
  obtain ⟨ξ₀,ξc,ξm,ξP,ξL⟩ := actual_fine_gap_lift_from_ordinary_mark
    (E j) hY (hYK j) (H.af j) (R j) y (hc.comp ac.continuousOn am) (hm.comp am) (hPhase'.comp a0)
  let ξ := ξ₀∘a
  have ξ'c : ContinuousOn ξ (Ioo 0 1) := ξc.comp ac.continuousOn am
  have ξ'm : MapsTo ξ (Ioo 0 1) (S (h j)) := ξm.comp am
  have ξ'P : ∀ t∈Ioo (0:ℝ) 1,P j (ξ t)=γ t := by
    intro t ht
    change P j (ξ₀ (a t))=γ t
    rw [ξP _ (am ht)]
    change γ (1-(1-t))=γ t
    congr 1
    ring
  have ξ'R : Tendsto ξ (𝓝[<] (1:ℝ)) (𝓝[S (h j)] (y:ℂ)) := ξL.comp a1
  let t₀ := (1:ℝ)/2
  have ht₀ : t₀∈Ioo (0:ℝ) 1 := by constructor <;> norm_num [t₀]
  obtain ⟨T,T',L,hT⟩ := (H.af i).exists_lift (H.af j) (ζm ht₀) (ξ'm ht₀)
    ((ζP _ ht₀).trans (ξ'P _ ht₀).symm)
  have hEq : ∀ t∈Ioo (0:ℝ) 1,T (ζ t)=ξ t :=
    (H.af j).uniq isPreconnected_Ioo (L.d.continuousOn.comp ζc ζm) ξ'c (L.m.comp ζm)
      (fun t ht=>(L.c _ (ζm ht)).trans ((ζP _ ht).trans (ξ'P _ ht).symm)) ht₀ hT
  exact ⟨ζ,ξ,ζc,ξ'c,ζm,ξ'm,ζP,ξ'P,ζL,ξ'R,T,T',L,hEq⟩

/-- True marked class of every completed physical fine gap with
accessible genuine intrinsic endpoints. The ordinary mark x is the
exact initial real coordinate. In the flower-trivial case the
terminal point is y minus the actual integer deck. Otherwise it is
the actual conformal far-side interval of a genuine Arc; the
boundary transition at that interval has exact target mark y. -/
theorem actual_fine_gap_marked_class {ι : Type*} {K : ι→Set ℂ} {Y : Set ℂ}
    {φ θ P : ι→ℂ→ℂ} {h : ι→ℝ} {N : ι→Filter ℂ}
    (H : Sys Y N P h) (hY : IsOpen Y) (E : ∀ i,ExteriorPair (K i) (φ i) (θ i))
    (hYK : ∀ i,Y⊆(K i)ᶜ) (R : ∀ i,ReflectedOrdinaryEnd (θ i) (P i) (h i))
    {i j : ι} (x y : ℝ) {γ : ℝ→ℂ}
    (hc : ContinuousOn γ (Ioo 0 1)) (hm : MapsTo γ (Ioo 0 1) Y)
    (hPhase : Tendsto (θ i∘γ) (𝓝[>] (0:ℝ)) (𝓝 ((R i).axisPhase x)))
    (hPhase' : Tendsto (θ j∘γ) (𝓝[<] (1:ℝ)) (𝓝 ((R j).axisPhase y))) :
    ∃ T T',∃ L : Lift (P i) (P j) (h i) (h j) T T',
      ∃ e : ℝ,∃ β : ProperIdealPath (h i) 0 e univ univ,
        β.path 0=(x:ℂ)∧(∀ t∈Ioo (0:I) 1,P i (β.path t)=γ (t:ℝ))∧
        ((i=j∧e=0∧∃ n:ℤ,β.path 1=((y-(n:ℝ)):ℂ)∧
            (∀ z∈S (h i),T z=z+n))∨
          (e=h i∧Nt (h i) (h j) T∧(β.path 1).re∈Jv (h i) (h j) T∧
            Tendsto T (𝓝[S (h i)] (β.path 1)) (𝓝[S (h j)] (y:ℂ)))) := by
  obtain ⟨ζ,ξ,ζc,ξc,ζm,ξm,ζP,ξP,ζL,ξR,T,T',L,hEq⟩ :=
    actual_fine_gap_two_lifts H hY E hYK R x y hc hm hPhase hPhase'
  have hInv (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : T' (ξ t)=ζ t := by
    rw [←hEq t ht,L.l _ (ζm ht)]
  rcases H.dich L with hN|⟨hij,n,hTn⟩
  · let a : Arc P h := ⟨i,j,T,T',L,hN⟩
    obtain ⟨r,rc,ra,rm,rl,rT⟩ := actual_far_boundary_both H a
    have hζR : Tendsto ζ (𝓝[<] (1:ℝ)) (𝓝 ((r y:ℂ)+(h i:ℂ)*Complex.I)) := by
      refine (((rl y).mono_right nhdsWithin_le_nhds).comp ξR).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
      exact hInv t ht
    obtain ⟨β,h0,h1,hβ⟩ := actual_complete_strip_path (e:=0) (f:=h i) ζc ζm
      (ζL.mono_right nhdsWithin_le_nhds) hζR (by simp) (by simp)
    refine ⟨T,T',L,h i,β,h0,fun t ht=>(congrArg (P i) (hβ t ht)).trans (ζP _ ht),Or.inr ⟨rfl,hN,?_,?_⟩⟩
    · rw [h1]
      simpa [a,Arc.J] using rm (mem_univ y)
    · rw [h1]
      exact rT y
  · have hζR : Tendsto ζ (𝓝[<] (1:ℝ)) (𝓝 ((y-(n:ℝ)):ℂ)) := by
      have he := (ξR.mono_right nhdsWithin_le_nhds).sub_const (n:ℂ)
      refine he.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
      rw [←hEq t ht,hTn _ (ζm ht)]
      ring
    obtain ⟨β,h0,h1,hβ⟩ := actual_complete_strip_path (e:=0) (f:=0) ζc ζm
      (ζL.mono_right nhdsWithin_le_nhds) hζR (by simp) (by simp)
    exact ⟨T,T',L,0,β,h0,fun t ht=>(congrArg (P i) (hβ t ht)).trans (ζP _ ht),
      Or.inl ⟨hij,rfl,n,h1,hTn⟩⟩

end GeneralMultibrot.CanonicalFullContinuum
