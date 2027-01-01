/-
Private general-degree Multibrot. AL6.3 actual coarse-cover splice:
infinite trivial/hop contacts are replaced by one path in the same
lifted fan neighborhood, then actual replacement-piece labels are
joined without changing deck. A finite alternating chain of such
junctions and replacement pieces yields a proper avoiding path in
the original marked side class.
-/
module
public import GeneralMultibrot.CanonicalActualCoarsePieceReplacement
public import GeneralMultibrot.CanonicalProperAvoidanceSplice

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.CanonicalIdeal
set_option maxHeartbeats 1800000

/-- Actual nonperiodic junction with infinitely many contacts. The
physical fan-avoiding open neighborhood is represented in the actual
coarse punctured domain. The original continuous lifted contact
labels and the two genuine replacement endpoint joins determine ONE
coarse lifted component; no infinite concatenation of paths used. -/
theorem actual_coarse_fan_junction_replace {Y : Set ℂ} (hY : IsOpen Y)
    {N : Filter ℂ} {P : ℂ→ℂ} {h : ℝ} (A : AF Y N P h)
    {x y x' y' : S h} (γ : Path x y)
    {G D : Set Y} (hG : IsClosed G) (hGD : G⊆D) (hD : IsOpen D)
    (hx : (A.maps.restrict : S h→Y) x∈G) (hy : (A.maps.restrict : S h→Y) y∈G)
    (gap : ∀ s t : I,(A.maps.restrict : S h→Y) (γ s)∈G→(A.maps.restrict : S h→Y) (γ t)∈G→s<t→
      (∀ u∈Ioo s t,(A.maps.restrict : S h→Y) (γ u)∉G)→
      ∃ β : Path ((A.maps.restrict : S h→Y) (γ s)) ((A.maps.restrict : S h→Y) (γ t)),
        (∀ u,β u∈D) ∧
        ((γ.subpath s t).map (A.actual_cover hY).continuous).Homotopic β)
    (hL : JoinedIn ((A.maps.restrict : S h→Y) ⁻¹' D) x' x)
    (hR : JoinedIn ((A.maps.restrict : S h→Y) ⁻¹' D) y y') :
    ∃ β : Path x' y',∀ u,(A.maps.restrict : S h→Y) (β u)∈D := by
  haveI : LocallyPathConnectedSpace (S h) := (isOpen_S h).locallyPathConnectedSpace
  haveI : ContractibleSpace (S h) := (convex_S h).contractibleSpace ⟨x,x.2⟩
  obtain ⟨_,_,_,hJoin⟩ := replace_all_excursions (A.actual_cover hY) γ hG hGD hD hx hy gap
  exact (hL.trans hJoin).trans hR

/-- Concatenate an actual finite chain of joined points in the common
avoiding lifted domain. This records endpoints throughout. -/
lemma actual_finite_joined_chain {X : Type*} [TopologicalSpace X] {D : Set X}
    (z : ℕ→X) (n : ℕ) (h0 : z 0∈D)
    (hstep : ∀ i<n,JoinedIn D (z i) (z (i+1))) :
    JoinedIn D (z 0) (z n) := by
  induction n with
  | zero => exact JoinedIn.refl h0
  | succ n ih =>
      exact (ih (fun i hi=>hstep i (hi.trans (Nat.lt_succ_self _)))).trans
        (hstep n (Nat.lt_succ_self _))

/-- True proper avoiding representative assembled from finite actual
replacement pieces and all their actual junction joins. These lie in
one SAME coarse lifted domain; the end slides remain inside the
specified original two ideal intervals. The theorem does not assume
a desired avoiding representative or a homotopy to one. -/
theorem actual_finite_AL_splice {h e f : ℝ} {J K : Set ℝ}
    {X : Type*} [TopologicalSpace X] {p : S h→X} {D : Set X}
    (hJ : Convex ℝ J) (hK : Convex ℝ K) (original : ProperIdealPath h e f J K)
    (z : ℕ→S h) (n : ℕ) (h0 : p (z 0)∈D)
    (hstep : ∀ i<n,JoinedIn (p⁻¹' D) (z i) (z (i+1)))
    {x y : ℂ} (hx : x.re∈J∧x.im=e) (hy : y.re∈K∧y.im=f)
    (α : Path x (z 0:ℂ)) (β : Path (z n:ℂ) y)
    (hα : ∀ t : I,0<t→∃ ht : α t∈S h,p ⟨α t,ht⟩∈D)
    (hβ : ∀ t : I,t<1→∃ ht : β t∈S h,p ⟨β t,ht⟩∈D) :
    ∃ γ : ProperIdealPath h e f J K,
      (∀ t (ht : t∈Ioo (0:I) 1),p ⟨γ.path t,γ.interior t ht⟩∈D) ∧
      ∃ H : C(I×I,ℂ),
        (∀ t,H (0,t)=original.path t)∧(∀ t,H (1,t)=γ.path t)∧
        (∀ s,∀ t∈Ioo (0:I) 1,H (s,t)∈S h)∧
        (∀ s,(H (s,0)).re∈J∧(H (s,0)).im=e)∧
        ∀ s,(H (s,1)).re∈K∧(H (s,1)).im=f := by
  obtain ⟨μ,hμ⟩ := actual_finite_joined_chain z n (D:=p⁻¹' D) h0 hstep
  exact actual_proper_avoiding_same_class hJ hK original hx hy α μ β hα hμ hβ

end GeneralMultibrot.CanonicalFullContinuum
