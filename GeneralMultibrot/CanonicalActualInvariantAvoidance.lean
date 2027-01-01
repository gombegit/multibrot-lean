/-
Private general-degree Multibrot. Direct actual AL6.3 invariant-class
avoidance assembly, without enumerating finitely/infinite many
junction excursions. Each internal actual fine contact gap is
replaced by its actual marked fine representative and true collar
joins; the physical coarse replacement is fixed-end homotopic via
one original pinned lift. Apply the checked closed-contact
replacement to the WHOLE union of nonperiodic material between
first and last contacts, rather than independently sliding each
junction. Attach the actual checked real-mark proper endpoints.
-/
module
public import GeneralMultibrot.CanonicalActualGapPhase
public import GeneralMultibrot.CanonicalActualALJunctionSplice

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
set_option maxHeartbeats 1800000

/-- One genuine internal fine contact gap admits an avoiding
fixed-end coarse physical representative. The actual old truncated
fine and coarse paths fix the same lift, the replacement is a real
fine marked representative, and the two actual fine low/far collar
joins plus two actual coarse endpoint tails retain the original
physical endpoint pair. No arbitrary deck matching. -/
theorem actual_internal_gap_fixed_end_avoidance {Y Z : Set ℂ} (hZ : IsOpen Z) (hYZ : Y⊆Z)
    {N M : Filter ℂ} {P Q : ℂ→ℂ} {h k : ℝ}
    (A : AF Y N P h) (B : AF Z M Q k)
    {x y u v : S h} {a₀ b₀ a b : S k}
    (old : Path a b) (α : Path x y) (β : Path u v) (γ : Path a₀ b₀)
    (hαγ : ∀ t,P (α t)=Q (γ t))
    {D : Set ℂ}
    (hL : JoinedIn (Subtype.val ⁻¹' (P⁻¹' D) : Set (S h)) x u)
    (hR : JoinedIn (Subtype.val ⁻¹' (P⁻¹' D) : Set (S h)) y v)
    (hβ : ∀ t,P (β t)∈D)
    (hOldL : JoinedIn (Subtype.val ⁻¹' (Q⁻¹' D) : Set (S k)) a a₀)
    (hOldR : JoinedIn (Subtype.val ⁻¹' (Q⁻¹' D) : Set (S k)) b₀ b) :
    ∃ μ : Path ((B.maps.restrict : S k→Z) a) ((B.maps.restrict : S k→Z) b),
      (∀ t,(μ t:ℂ)∈D)∧(old.map (B.actual_cover hZ).continuous).Homotopic μ := by
  haveI : ContractibleSpace (S k) := (convex_S k).contractibleSpace ⟨a,a.2⟩
  obtain ⟨a',b',μ,hμP,hμ,hL',hR'⟩ := actual_coarse_marked_piece_replace
    hZ hYZ A B α β γ hαγ hL hR hβ
  have hMid : JoinedIn (Subtype.val ⁻¹' (Q⁻¹' D) : Set (S k)) a' b' := ⟨μ,hμ⟩
  obtain ⟨ν,hν⟩ := hOldL.trans (hL'.trans (hMid.trans (hR'.symm.trans hOldR)))
  let ρ := ν.map (B.actual_cover hZ).continuous
  exact ⟨ρ,fun t=>hν t,(SimplyConnectedSpace.paths_homotopic old ν).map
    ⟨B.maps.restrict,(B.actual_cover hZ).continuous⟩⟩

/-- Global closed-contact replacement across the entire actual
nonperiodic contact set, then attach actual already-marked prefix and
suffix. No list length or finite gap sorting; any gap that has a
correct avoiding fixed-end replacement is absorbed by the genuine
covering over the full open coarse avoiding domain. This is the
finite invariant-class representative assembly once actual internal
gap replacements are supplied. -/
theorem actual_invariant_class_global_avoidance {Y : Set ℂ} (hY : IsOpen Y)
    {N : Filter ℂ} {P : ℂ→ℂ} {h e f : ℝ} (A : AF Y N P h)
    {J K : Set ℝ} (hJ : Convex ℝ J) (hK : Convex ℝ K)
    (original : ProperIdealPath h e f J K)
    {p q u v : S h} (γ : Path p q)
    {G D : Set Y} (hG : IsClosed G) (hGD : G⊆D) (hD : IsOpen D)
    (hp : (A.maps.restrict : S h→Y) p∈G) (hq : (A.maps.restrict : S h→Y) q∈G)
    (gap : ∀ s t : I,(A.maps.restrict : S h→Y) (γ s)∈G→(A.maps.restrict : S h→Y) (γ t)∈G→s<t→
      (∀ w∈Ioo s t,(A.maps.restrict : S h→Y) (γ w)∉G)→
      ∃ μ : Path ((A.maps.restrict : S h→Y) (γ s)) ((A.maps.restrict : S h→Y) (γ t)),
        (∀ w,μ w∈D)∧((γ.subpath s t).map (A.actual_cover hY).continuous).Homotopic μ)
    (hL : JoinedIn ((A.maps.restrict : S h→Y) ⁻¹' D) u p)
    (hR : JoinedIn ((A.maps.restrict : S h→Y) ⁻¹' D) q v)
    {x y : ℂ} (hx : x.re∈J∧x.im=e) (hy : y.re∈K∧y.im=f)
    (α : Path x (u:ℂ)) (β : Path (v:ℂ) y)
    (hα : ∀ t:I,0<t→∃ ht:α t∈S h,(A.maps.restrict : S h→Y) ⟨α t,ht⟩∈D)
    (hβ : ∀ t:I,t<1→∃ ht:β t∈S h,(A.maps.restrict : S h→Y) ⟨β t,ht⟩∈D) :
    ∃ δ : ProperIdealPath h e f J K,
      (∀ t (ht : t∈Ioo (0:I) 1),(A.maps.restrict : S h→Y) ⟨δ.path t,δ.interior t ht⟩∈D)∧
      ∃ M : C(I×I,ℂ),
        (∀ t,M (0,t)=original.path t)∧(∀ t,M (1,t)=δ.path t)∧
        (∀ s,∀ t∈Ioo (0:I) 1,M (s,t)∈S h)∧
        (∀ s,(M (s,0)).re∈J∧(M (s,0)).im=e)∧
        ∀ s,(M (s,1)).re∈K∧(M (s,1)).im=f := by
  obtain ⟨μ,hμ⟩ := actual_coarse_fan_junction_replace hY A γ hG hGD hD hp hq gap hL hR
  exact actual_proper_avoiding_same_class hJ hK original hx hy α μ β hα hμ hβ

end GeneralMultibrot.CanonicalFullContinuum
