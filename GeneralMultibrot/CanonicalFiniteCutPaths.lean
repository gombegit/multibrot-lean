/-
Private general-degree Multibrot. AL 6.4 finite-crossing representative
from actual local cut charts and compact subdivision. Paths may be
nonembedded; the proof counts genuine parameter crossing times, includes
all endpoint degeneracies, and preserves the fixed-end homotopy class.
-/
module
public import GeneralMultibrot.TauCeti.Topology.Homotopy.Path
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
public import GeneralMultibrot.CanonicalActualFirstVertical

@[expose] public section
open Set Filter Topology Function Complex Metric unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal

def FiniteCutTimes {X : Type*} [TopologicalSpace X] (C : Set X) {a b : X} (γ : Path a b) : Prop :=
  {t : I|γ t∈C}.Finite

lemma finite_cut_trans {X : Type*} [TopologicalSpace X] {C : Set X} {a b c : X}
    {α : Path a b} {β : Path b c} (hα : FiniteCutTimes C α) (hβ : FiniteCutTimes C β) :
    FiniteCutTimes C (α.trans β) := by
  let l : I→I := fun t=>⟨(t:ℝ)/2,by constructor <;> linarith [t.2.1,t.2.2]⟩
  let r : I→I := fun t=>⟨((t:ℝ)+1)/2,by constructor <;> linarith [t.2.1,t.2.2]⟩
  apply ((hα.image l).union (hβ.image r)).subset
  intro t ht
  change (α.trans β) t∈C at ht
  rw [Path.trans_apply] at ht
  split_ifs at ht with h
  · apply Or.inl
    refine ⟨_,ht,?_⟩
    apply Subtype.ext
    dsimp [l]
    ring
  · apply Or.inr
    refine ⟨_,ht,?_⟩
    apply Subtype.ext
    dsimp [r]
    ring

/-- Straight segment has at most one hit on an ordinary horizontal
line unless it lies entirely on that line. An endpoint off the line
excludes the latter possibility. -/
lemma segment_im_finite {a b : ℂ} {θ : ℝ} (h : a.im≠θ∨b.im≠θ) :
    FiniteCutTimes {z : ℂ|z.im=θ} (Path.segment a b) := by
  apply Set.Subsingleton.finite
  intro t ht u hu
  have hForm (s : I) : ((Path.segment a b) s).im=(s:ℝ)*(b.im-a.im)+a.im := by
    simp [Path.segment_apply,AffineMap.lineMap_apply_module',Complex.real_smul,mul_im]
  change ((Path.segment a b) t).im=θ at ht
  change ((Path.segment a b) u).im=θ at hu
  rw [hForm] at ht hu
  have hneq : b.im-a.im≠0 := by
    intro e
    rw [e,mul_zero,zero_add] at ht
    have ha : a.im=θ := ht
    have hb : b.im=θ := by linarith
    exact h.elim (fun ha'=>ha' ha) (fun hb'=>hb' hb)
  apply Subtype.ext
  have eq : ((t:ℝ)-(u:ℝ))*(b.im-a.im)=0 := by linear_combination ht-hu
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right hneq)

/-- Real local straightening chart for an actual cut set in a planar
physical surface. The second complex coordinate is the ordinary
ray phase on a genuine collar chart; no smoothness of physical
boundary is asserted. -/
structure LocalCutChart {X : Type*} [TopologicalSpace X] (C : Set X) where
  U : Set X
  V : Set ℂ
  Uopen : IsOpen U
  Vopen : IsOpen V
  Vconv : Convex ℝ V
  e : U ≃ₜ V
  θ : ℝ
  mark : ∀ x : U,(x:X)∈C↔((e x:V):ℂ).im=θ

/-- In a true local straightening chart, any path segment can be
homotoped rel endpoints into two line segments in the chart, through
one off-line point, and mapped back. Its cut times are finite,
whether or not either partition vertex lies on the cut. -/
theorem LocalCutChart.replace {X : Type*} [TopologicalSpace X] {C : Set X}
    (M : LocalCutChart C) {a b : X} (γ : Path a b) (hγ : ∀ t,γ t∈M.U) :
    ∃ β : Path a b,γ.Homotopic β∧FiniteCutTimes C β := by
  let a' : M.U := ⟨a,γ.source ▸ hγ 0⟩
  let b' : M.U := ⟨b,γ.target ▸ hγ 1⟩
  let u := M.e a'
  let v := M.e b'
  obtain ⟨q,hq⟩ : ∃ q : M.V,(q:ℂ).im≠M.θ := by
    by_cases he : (u:ℂ).im=M.θ
    · obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp M.Vopen u u.2
      let q : ℂ := (u:ℂ)+(ε/2:ℝ)*Complex.I
      have hqb : q∈ball (u:ℂ) ε := by
        rw [Metric.mem_ball,Complex.dist_eq,show q-(u:ℂ)=((ε/2:ℝ):ℂ)*Complex.I by dsimp [q];push_cast;ring]
        rw [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hε)]
        exact half_lt_self hε
      refine ⟨⟨q,hBall hqb⟩,?_⟩
      change q.im≠M.θ
      simp [q,he]
      exact hε.ne'
    · exact ⟨u,he⟩
  let p := Path.segment (u:ℂ) (q:ℂ)
  let r := Path.segment (q:ℂ) (v:ℂ)
  have hp : ∀ t,p t∈M.V := fun t=>M.Vconv.segment_subset u.2 q.2 (by rw [←Path.range_segment];exact mem_range_self _)
  have hr : ∀ t,r t∈M.V := fun t=>M.Vconv.segment_subset q.2 v.2 (by rw [←Path.range_segment];exact mem_range_self _)
  let p' := p.codRestrict hp
  let r' := r.codRestrict hr
  let vPath : Path u v := p'.trans r'
  let wPath : Path a' b' := ((vPath.map M.e.symm.continuous).cast (by simp [u]) (by simp [v]))
  let γ' : Path a' b' := γ.codRestrict hγ
  let β := wPath.map continuous_subtype_val
  letI : ContractibleSpace M.V := M.Vconv.contractibleSpace ⟨u,u.2⟩
  letI : SimplyConnectedSpace M.U := M.e.toHomotopyEquiv.simplyConnectedSpace
  have hh := (SimplyConnectedSpace.paths_homotopic γ' wPath).map ⟨Subtype.val,continuous_subtype_val⟩
  have hEq : γ'.map continuous_subtype_val=γ :=
    Path.map_codRestrict (x:=a') (y:=b') γ hγ
  rw [hEq] at hh
  refine ⟨β,hh,?_⟩
  have hF : FiniteCutTimes {z : ℂ|z.im=M.θ} (p.trans r) :=
    finite_cut_trans (segment_im_finite (Or.inr hq)) (segment_im_finite (Or.inl hq))
  apply hF.subset
  intro t ht
  have hm : ((wPath t : M.U):X)∈C := ht
  have hh := (M.mark (wPath t)).mp hm
  change ((M.e (wPath t):M.V):ℂ).im=M.θ at hh
  have hEq : M.e (wPath t)=vPath t := by
    change M.e (M.e.symm (vPath t))=vPath t
    exact M.e.apply_symm_apply _
  rw [hEq] at hh
  change ((p.trans r) t).im=M.θ
  rw [Path.trans_apply]
  dsimp [vPath,p',r'] at hh
  rw [Path.trans_apply] at hh
  split_ifs at hh ⊢ <;> simpa only [Path.codRestrict_coe] using hh

lemma finite_cut_concat {X : Type*} [TopologicalSpace X] {C : Set X} {n : ℕ}
    (p : Fin (n+1)→X) (F : (i : Fin n)→Path (p i.castSucc) (p i.succ))
    (hp : p 0∉C) (hF : ∀ i,FiniteCutTimes C (F i)) :
    FiniteCutTimes C (Path.concat p F) := by
  induction n with
  | zero =>
    rw [Path.concat_zero]
    have he : {t : I|(Path.refl (p 0)) t∈C}=∅ := by ext t;simp [hp]
    unfold FiniteCutTimes
    rw [he];exact finite_empty
  | succ n ih =>
    rw [Path.concat_succ]
    apply finite_cut_trans
    · exact ih _ _ (by simpa) (fun i=>hF i.castSucc)
    · exact hF (Fin.last n)

/-- Compact subdivision by the actual local flow boxes, followed by
finite two-segment replacements, produces a fixed-end homotopic path
with a genuine finite crossing-time set. -/
theorem actual_finite_crossing_path {X : Type*} [TopologicalSpace X] {C : Set X}
    (hBox : ∀ x : X,∃ M : LocalCutChart C,x∈M.U)
    {a b : X} (γ : Path a b) (ha : a∉C) :
    ∃ β : Path a b,γ.Homotopic β∧FiniteCutTimes C β := by
  choose M hM using hBox
  obtain ⟨n,t,ht0,ht1,_,ht⟩ := γ.exists_monotone_range_subpath_subset
    (U:=fun x=> (M x).U) (fun s=>⟨γ s,γ.continuous.continuousAt.preimage_mem_nhds
      (((M (γ s)).Uopen).mem_nhds (hM _))⟩)
  have hrep : ∀ i : Fin n,∃ β : Path (γ (t i.castSucc)) (γ (t i.succ)),
      (γ.subpath (t i.castSucc) (t i.succ)).Homotopic β∧FiniteCutTimes C β := by
    intro i
    obtain ⟨x,hx⟩ := ht i
    exact (M x).replace _ (fun s=>hx ⟨s,rfl⟩)
  choose G hG hFin using hrep
  let β' := Path.concat (γ ∘ t) G
  have h0 : a=γ (t 0) := by rw [ht0,γ.source]
  have h1 : b=γ (t (Fin.last n)) := by rw [ht1,γ.target]
  let β := β'.cast h0 h1
  have hh := (Path.Homotopic.concat_subpath γ t).symm.trans
    (Path.Homotopic.concat_hcomp (γ∘t) _ G hG)
  have hh' := hh.pathCast h0 h1
  have hγ' : (γ.subpath (t 0) (t (Fin.last n))).cast h0 h1=γ := by
    apply Path.ext
    funext s
    rw [Path.cast_coe,ht0,ht1,Path.subpath_zero_one]
    simp only [Path.cast_coe]
  rw [hγ'] at hh'
  refine ⟨β,hh',?_⟩
  exact finite_cut_concat (γ∘t) G (by simpa [ht0] using ha) hFin

end GeneralMultibrot.CanonicalIdeal
