/-
Private general-degree Multibrot. Actual AL §1.1 based-loop reflection
for two bounded simply connected physical disks carrying the same
marked holes inside one common full bush. An arbitrary continuous
surface map that is identity near the whole bush and has no extra
preimages of the removed holes admits a homotopy left inverse after
the true annular compression. Thus pi_1 reflection is proved without
assuming a free-generator basis or local connectivity.
-/
module
public import GeneralMultibrot.CanonicalDiskCompression
public import GeneralMultibrot.TauCeti.Topology.Homotopy.Path
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

@[expose] public section
open Set Filter Topology Function Complex Metric Bornology unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum

/-- Compress the physical disk minus any actual subset of the bush.
Everything outside the bush stays outside; everything in the bush is
fixed, including points of the domain between its removed subcontinua. -/
def DiskCompression.restrict {U K O C : Set ℂ} (D : DiskCompression U K O)
    (hC : C⊆K) : C(I × ↥(U\C),↥(U\C)) := by
  let j : ↥(U\C)→U := fun z=>⟨z,z.2.1⟩
  let H : I × ↥(U\C)→U := fun q=>D.H (q.1,j q.2)
  have hc : Continuous H := D.H.continuous.comp (continuous_id.prodMap
    (continuous_subtype_val.subtype_mk _))
  refine ⟨fun q=>⟨H q,(H q).2,?_⟩,(continuous_subtype_val.comp hc).subtype_mk _⟩
  by_cases hz : (q.2:ℂ)∈K
  · dsimp [H]
    rw [D.eqOn q.1 (j q.2) (D.coversK hz)]
    exact q.2.2.2
  · exact fun h=>D.preserve q.1 (j q.2) hz (hC h)

lemma DiskCompression.restrict_zero {U K O C : Set ℂ} (D : DiskCompression U K O)
    (hC : C⊆K) (z : ↥(U\C)) : D.restrict hC (0,z)=z := by
  apply Subtype.ext
  change (D.H (0,⟨z,z.2.1⟩):ℂ)=z
  rw [D.atZero]

lemma DiskCompression.restrict_final {U K O C : Set ℂ} (D : DiskCompression U K O)
    (hC : C⊆K) (z : ↥(U\C)) : (D.restrict hC (1,z):ℂ)∈O :=
  D.final ⟨z,z.2.1⟩

lemma DiskCompression.restrict_fixed {U K O C : Set ℂ} (D : DiskCompression U K O)
    (hC : C⊆K) (t : I) (z : ↥(U\C)) (hz : (z:ℂ)∈D.fixed) :
    D.restrict hC (t,z)=z := by
  apply Subtype.ext
  change (D.H (t,⟨z,z.2.1⟩):ℂ)=z
  rw [D.eqOn t ⟨z,z.2.1⟩ hz]

/-- A common homotopic factor preserves based-loop reflection. The
basepoint tracks are identical for the two loops in each square, so
the true path-groupoid cancellation gives based, not merely free,
homotopy reflection. -/
theorem actual_homotopy_left_inverse_reflects {X : Type*} [TopologicalSpace X]
    {r s : C(X,X)} (H : (ContinuousMap.id X).Homotopy r) (K : s.Homotopy r)
    {x : X} (α β : Path x x)
    (hs : (α.map s.continuous).Homotopic (β.map s.continuous)) :
    α.Homotopic β := by
  have hα := Path.Homotopic.map_trans_evalAt K α
  have hβ := Path.Homotopic.map_trans_evalAt K β
  have hr : (α.map r.continuous).Homotopic (β.map r.continuous) :=
    Path.Homotopic.trans_left_cancel (hα.symm.trans
      ((hs.hcomp (Path.Homotopic.refl _)).trans hβ))
  have kα := Path.Homotopic.map_trans_evalAt H α
  have kβ := Path.Homotopic.map_trans_evalAt H β
  have h := Path.Homotopic.trans_right_cancel
    (kα.trans (((Path.Homotopic.refl _).hcomp hr).trans kβ.symm))
  simpa using h

/-- Actual AL inclusion on a pair of disks minus the same removed
continua has a homotopy-left-inverse based-loop reflection if it is
identity near their common full bush. The removed set C may be
disconnected or non-LC; only its compact enclosing bush K must be a
full nontrivial continuum. The actual map need not be one-to-one. -/
theorem actual_common_bush_pi_one_reflection {U V K C O : Set ℂ}
    (hU : IsOpen U) (hUs : IsSimplyConnected U) (hUb : IsBounded U)
    (hV : IsOpen V) (hVs : IsSimplyConnected V) (hVb : IsBounded V)
    (hK : IsCompact K) (hKc : IsPreconnected K) (hKf : IsPreconnected Kᶜ)
    (hKn : K.Nontrivial) (hKU : K⊆U) (hKV : K⊆V) (hC : C⊆K)
    (hO : IsOpen O) (hKO : K⊆O) (hOU : O⊆U) (hOV : O⊆V)
    {J : ℂ→ℂ} (Jm : MapsTo J (U\C) (V\C)) (Jc : ContinuousOn J (U\C))
    (Jid : EqOn J id O) :
    ∀ (hJ : Continuous Jm.restrict) (x : ↥(U\C)) (α β : Path x x),
      (α.map hJ).Homotopic (β.map hJ)→α.Homotopic β := by
  obtain ⟨D₂⟩ := actual_disk_compression hV hVs hVb hK hKc hKf hKn hKV hO hKO
  obtain ⟨D₁⟩ := actual_disk_compression hU hUs hUb hK hKc hKf hKn hKU
    (hO.inter D₂.fixedOpen) (subset_inter hKO D₂.coversK)
  let X : Set ℂ := U\C
  let Y : Set ℂ := V\C
  let H₁ := D₁.restrict hC
  let H₂ := D₂.restrict hC
  let r : C(X,X) := H₁.comp ⟨fun x=>(1,x),continuous_const.prodMk continuous_id⟩
  let j : C(X,Y) := ⟨Jm.restrict,(continuousOn_iff_continuous_restrict.mp Jc).subtype_mk _⟩
  let r₂ : C(Y,X) := ⟨fun x=>⟨H₂ (1,x),hOU (D₂.restrict_final hC x),(H₂ (1,x)).2.2⟩,
    (continuous_subtype_val.comp (H₂.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  let s : C(X,X) := r₂.comp j
  have hsr : ∀ x : X,s (r x)=r x := by
    intro x
    have hxO := D₁.restrict_final hC x
    have hJr : J (r x:ℂ)=(r x:ℂ) := Jid hxO.1
    have hjfix : (j (r x):ℂ)∈D₂.fixed := by
      change J (r x:ℂ)∈D₂.fixed
      rw [hJr]
      exact hxO.2
    have h2 := D₂.restrict_fixed hC 1 (j (r x)) hjfix
    apply Subtype.ext
    change (H₂ (1,j (r x)):ℂ)=(r x:ℂ)
    rw [h2]
    exact hJr
  let F : (ContinuousMap.id X).Homotopy r :=
    ⟨H₁,fun x=>D₁.restrict_zero hC x,fun _=>rfl⟩
  let G : s.Homotopy r :=
    ⟨s.comp H₁,fun x=>by change s (H₁ (0,x))=s x;rw [D₁.restrict_zero hC x],
      fun x=>hsr x⟩
  intro hJ x α β hab
  have h := hab.map r₂
  have ha : (α.map hJ).map r₂.continuous=α.map s.continuous := by ext t;rfl
  have hb : (β.map hJ).map r₂.continuous=β.map s.continuous := by ext t;rfl
  exact actual_homotopy_left_inverse_reflects F G α β (ha ▸ hb ▸ h)

end GeneralMultibrot.CanonicalFullContinuum
