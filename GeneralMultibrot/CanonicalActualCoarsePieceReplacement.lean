/-
Private general-degree Multibrot. The exact coarser-cover deck
compatibility of a replacement of one finer marked piece. Match the
actual original coarser lift at one real physical point; the true
covering uniqueness pins the whole piece. True connected fine collar
joins at both ends then map to the SAME coarse lifted components.
This is the finite essential-piece junction interface for AL6.3.
-/
module
public import GeneralMultibrot.CanonicalAllMarkedWidthMonotonicity
public import GeneralMultibrot.CanonicalLowMarkedRectangle

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.CanonicalIdeal
set_option maxHeartbeats 1800000

/-- Actual coarse lift of a replacement fine middle piece. Its two
coarse deck labels are fixed by the original fine middle and actual
joined low/far marked-collar paths; replacing the essential piece
cannot independently choose either deck. -/
theorem actual_coarse_marked_piece_replace {Y Z : Set ℂ} (hZ : IsOpen Z) (hYZ : Y⊆Z)
    {N M : Filter ℂ} {P Q : ℂ→ℂ} {h k : ℝ}
    (A : AF Y N P h) (B : AF Z M Q k)
    {x y u v : S h} {a b : S k}
    (α : Path x y) (β : Path u v) (γ : Path a b)
    (hαγ : ∀ t,P (α t)=Q (γ t))
    {D₀ D₁ D : Set ℂ}
    (hL : JoinedIn (Subtype.val ⁻¹' (P⁻¹' D₀) : Set (S h)) x u)
    (hR : JoinedIn (Subtype.val ⁻¹' (P⁻¹' D₁) : Set (S h)) y v)
    (hβ : ∀ t,P (β t)∈D) :
    ∃ a' b' : S k,∃ β' : Path a' b',
      (∀ t,Q (β' t)=P (β t))∧(∀ t,Q (β' t)∈D)∧
      JoinedIn (Subtype.val ⁻¹' (Q⁻¹' D₀) : Set (S k)) a a' ∧
      JoinedIn (Subtype.val ⁻¹' (Q⁻¹' D₁) : Set (S k)) b b' := by
  have hbase : Q a=P x := by simpa using (hαγ 0).symm
  obtain ⟨L,Ld,Lm,Le,Lx⟩ := B.lift (S h) (isOpen_S h) (convex_S h)
    P A.diff (fun z hz=>hYZ (A.maps hz)) x x.2 a a.2 hbase
  let F : S h→S k := fun z=>⟨L z,Lm z.2⟩
  have hF : Continuous F :=
    (continuousOn_iff_continuous_domRestrict.mp Ld.continuousOn).subtype_mk _
  have hFx : F x=a := Subtype.ext Lx
  have hγ : ∀ t,F (α t)=γ t := by
    let g₁ : I→S k := F∘α
    let g₂ : I→S k := γ
    have h₁ : Continuous g₁ := hF.comp α.continuous
    have h₂ : Continuous g₂ := γ.continuous
    have heq : B.maps.restrict∘g₁=B.maps.restrict∘g₂ := by
      funext t
      apply Subtype.ext
      exact (Le _ (α t).2).trans (hαγ t)
    have h0 : g₁ 0=g₂ 0 := by dsimp [g₁,g₂];rw [α.source,γ.source,hFx]
    have he := (B.actual_cover hZ).eq_of_comp_eq h₁ h₂ heq 0 h0
    exact fun t=>congrFun he t
  have hFy : F y=b := by simpa using hγ 1
  let β' := β.map hF
  refine ⟨F u,F v,β',fun t=>Le _ (β t).2,fun t=>by change Q (F (β t))∈D;rw [Le _ (β t).2];exact hβ t,?_,?_⟩
  · obtain ⟨σp,hσp⟩ := hL
    refine ⟨(σp.map hF).cast hFx.symm rfl,fun t=>?_⟩
    change Q (F (σp t))∈D₀
    rw [Le _ (σp t).2]
    exact hσp t
  · obtain ⟨σp,hσp⟩ := hR
    refine ⟨(σp.map hF).cast hFy.symm rfl,fun t=>?_⟩
    change Q (F (σp t))∈D₁
    rw [Le _ (σp t).2]
    exact hσp t

/-- Actual connected low-rectangle joins at a common marked end,
and their far analogues via one genuine fine flower transition. -/
theorem actual_fine_low_rectangle_join {Y : Set ℂ} {N : Filter ℂ}
    {P : ℂ→ℂ} {h : ℝ} (A : AF Y N P h)
    {x y : S h} {a b τ : ℝ} (hx : (x:ℂ)∈lowRect a b τ) (hy : (y:ℂ)∈lowRect a b τ)
    {D : Set ℂ} (hD : ∀ z∈S h,z∈lowRect a b τ→P z∈D) :
    JoinedIn (Subtype.val ⁻¹' (P⁻¹' D) : Set (S h)) x y := by
  let L : Set (S h) := Subtype.val ⁻¹' lowRect a b τ
  have hC : Convex ℝ (S h∩lowRect a b τ) := (convex_S h).inter (lowRect_convex a b τ)
  have hP : IsPathConnected (S h∩lowRect a b τ) := hC.isPathConnected ⟨x,x.2,hx⟩
  have hEq : (Subtype.val : S h→ℂ)⁻¹' (S h∩lowRect a b τ)=L := by
    ext z;exact ⟨fun hz=>hz.2,fun hz=>⟨z.2,hz⟩⟩
  have hL : IsPathConnected L := hEq ▸ hP.preimage_coe inter_subset_left
  exact (hL.joinedIn x hx y hy).mono (fun z hz=>hD z z.2 hz)

/-- The true far end of one fine Arc is the other actual AF lower
end. Join its two truncation points in that precise far rectangle,
then transport via the inverse biholomorphic flower transition. -/
theorem actual_fine_far_rectangle_join {Y : Set ℂ} {N : Filter ℂ}
    {P Q T R : ℂ→ℂ} {h k : ℝ} (B : AF Y N Q k)
    (L : Lift P Q h k T R) {x y : S h} {a b τ : ℝ}
    (hx : T x∈lowRect a b τ) (hy : T y∈lowRect a b τ)
    {D : Set ℂ} (hD : ∀ z∈S k,z∈lowRect a b τ→Q z∈D) :
    JoinedIn (Subtype.val ⁻¹' (P⁻¹' D) : Set (S h)) x y := by
  let u : S k := ⟨T x,L.m x.2⟩
  let v : S k := ⟨T y,L.m y.2⟩
  obtain ⟨γ,hγ⟩ := actual_fine_low_rectangle_join B (x:=u) (y:=v) hx hy hD
  let F : S k→S h := fun z=>⟨R z,L.m' z.2⟩
  have hF : Continuous F :=
    (continuousOn_iff_continuous_domRestrict.mp L.d'.continuousOn).subtype_mk _
  have hFu : F u=x := Subtype.ext (L.l _ x.2)
  have hFv : F v=y := Subtype.ext (L.l _ y.2)
  refine ⟨(γ.map hF).cast hFu.symm hFv.symm,fun t=>?_⟩
  change P (R (γ t))∈D
  rw [L.symm.c _ (γ t).2]
  exact hγ t

end GeneralMultibrot.CanonicalFullContinuum
