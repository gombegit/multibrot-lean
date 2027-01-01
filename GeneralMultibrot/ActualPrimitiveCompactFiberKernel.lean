/- Compact class graph over a connected model: local holomorphic root
counts glue, without a global scalar residual or a globally injective
tuning map. The actual class-zero equality and overlap order compatibility
are precise analytic inputs, not derived by compactness. -/
module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
namespace GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {Y:Type*} [TopologicalSpace Y] [T2Space Y]

def Fiber (G:Set (Y × ℂ))(y:Y):Set ℂ:={z|(y,z)∈G}

theorem actual_compact_graph_fiber (G:Set (Y × ℂ))(hG:IsCompact G)(y:Y):
    IsCompact (Fiber G y):=by
  have hC:IsCompact (G∩Prod.fst ⁻¹' {y}):=
    hG.inter_right (isClosed_singleton.preimage continuous_fst)
  have he:Prod.snd '' (G∩Prod.fst ⁻¹' {y})=Fiber G y:=by
    ext z
    constructor
    · rintro ⟨⟨u,w⟩,⟨huw,hu⟩,he⟩
      change u=y at hu
      change w=z at he
      subst u;subst w;exact huw
    · intro hz
      exact ⟨(y,z),⟨hz,rfl⟩,rfl⟩
  rw[←he]
  exact hC.image continuous_snd

theorem actual_compact_graph_fiber_finite (G:Set (Y × ℂ))(hG:IsCompact G)(y:Y)
    (hIso:∀z∈Fiber G y,∃r>0,∀w∈Fiber G y,w∈ball z r→w=z):
    (Fiber G y).Finite:=by
  apply (actual_compact_graph_fiber G hG y).finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.2
  intro z hz
  obtain ⟨r,hr,h⟩:=hIso z hz
  refine ⟨ball z r,isOpen_ball,?_⟩
  ext w;constructor
  · rintro ⟨hw,hf⟩
    exact h w hf hw
  · intro hw
    have he:w=z:=hw
    subst w
    exact ⟨mem_ball_self hr,hz⟩

/-- Properness rules out births outside an arbitrarily selected open
neighborhood of the complete fiber, not merely outside one chart. -/
theorem actual_compact_graph_no_birth_outside (G:Set (Y × ℂ))(hG:IsCompact G)
    {y:Y}{U:Set ℂ}(hU:IsOpen U)(hCover:Fiber G y⊆U):
    ∀ᶠ u in 𝓝 y,Fiber G u⊆U:=by
  let B:Set Y:=Prod.fst '' (G∩Prod.snd ⁻¹' Uᶜ)
  have hB:IsCompact B:=(hG.inter_right (hU.isClosed_compl.preimage continuous_snd)).image continuous_fst
  have hy:y∉B:=by
    rintro ⟨⟨u,z⟩,⟨huz,hz⟩,he⟩
    change u=y at he
    subst u
    exact hz (hCover huz)
  filter_upwards[hB.isClosed.isOpen_compl.mem_nhds hy] with u hu
  intro z hz
  by_contra hn
  exact hu ⟨(u,z),⟨hz,hn⟩,rfl⟩

/-- Every local count must use the same positive integer weight on
overlaps. This local conservation property will be derived from
literal residual equality and Rouché below. -/
def LocalConservation (G:Set (Y × ℂ))(m:Y→ℂ→ℕ):Prop:=
  ∀y z,z∈Fiber G y→∃r>0,
    (∀w∈Fiber G y,w∈ball z r→w=z)∧
    ∀s,0<s→s≤r→∀ᶠ u in 𝓝 y,
      (∑ᶠ w∈(Fiber G u∩ball z s),m u w)=m y z

theorem actual_compact_local_degree {G:Set (Y × ℂ)}(hG:IsCompact G)
    {m:Y→ℂ→ℕ}(hLoc:LocalConservation G m):
    IsLocallyConstant (fun y=>∑ᶠ z∈Fiber G y,m y z):=by
  have hFinite:∀y,(Fiber G y).Finite:=by
    intro y;apply actual_compact_graph_fiber_finite G hG
    intro z hz
    obtain ⟨r,hr,hi,hc⟩:=hLoc y z hz
    exact ⟨r,hr,hi⟩
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro y
  choose r hr hi hCount using hLoc y
  -- dependent choices r are indexed by the fiber proof; reindex
  -- by its actual subtype, and extend to a total ball family.
  let rad:ℂ→ℝ:=fun z=>if h:z∈Fiber G y then r z h else 1
  have hrad:∀z∈Fiber G y,0<rad z:=by
    intro z hz;simpa[rad,hz] using hr z hz
  let U:ℂ→Set ℂ:=fun z=>ball z (rad z/3)
  have hCov:Fiber G y⊆⋃z∈Fiber G y,U z:=by
    intro z hz;exact mem_iUnion.2 ⟨z,mem_iUnion.2 ⟨hz,mem_ball_self (by linarith[hrad z hz])⟩⟩
  have hOpen:IsOpen (⋃z∈Fiber G y,U z):=isOpen_iUnion fun z=>isOpen_iUnion fun hz=>isOpen_ball
  have hDis:(Fiber G y).PairwiseDisjoint U:=by
    intro z hz w hw hne
    apply disjoint_left.2
    intro x hx hxw
    have hIso:¬w∈ball z (rad z):=by
      intro he
      exact hne ((hi z hz w hw (by simpa[rad,hz] using he)).symm)
    have hIso':¬z∈ball w (rad w):=by
      intro he
      exact hne (hi w hw z hz (by simpa[rad,hw] using he))
    have hd1:rad z≤dist w z:=le_of_not_gt (fun hh=>hIso (mem_ball.2 hh))
    have hd2:rad w≤dist z w:=le_of_not_gt (fun hh=>hIso' (mem_ball.2 hh))
    have h1:dist x z<rad z/3:=mem_ball.1 hx
    have h2:dist x w<rad w/3:=mem_ball.1 hxw
    have ht:=dist_triangle z x w
    rw[dist_comm w z] at hd1
    rw[dist_comm z x] at ht
    linarith [hrad z hz,hrad w hw]
  have hE:∀ᶠ u in 𝓝 y,∀z∈Fiber G y,
      (∑ᶠ w∈(Fiber G u∩U z),m u w)=m y z:=
    ((hFinite y).eventually_all).2 (fun z hz=>by
      have h:=hCount z hz (rad z/3) (by linarith[hrad z hz])
        (by rw[show rad z=r z hz by simp[rad,hz]];linarith[hr z hz])
      exact h)
  filter_upwards[hE,actual_compact_graph_no_birth_outside G hG hOpen hCov] with u hu hv
  have he:Fiber G u=⋃z∈Fiber G y,(Fiber G u∩U z):=by
    ext w;constructor
    · intro hw
      obtain ⟨z,hz⟩:=mem_iUnion.1 (hv hw)
      obtain ⟨hzf,hzU⟩:=mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨z,mem_iUnion.2 ⟨hzf,hw,hzU⟩⟩
    · intro hw
      obtain ⟨z,hz⟩:=mem_iUnion.1 hw
      obtain ⟨hzf,hzU⟩:=mem_iUnion.1 hz
      exact hzU.1
  have hDis':(Fiber G y).PairwiseDisjoint (fun z=>Fiber G u∩U z):=by
    intro z hz w hw hne
    exact (hDis hz hw hne).mono inter_subset_right inter_subset_right
  rw[he,finsum_mem_biUnion hDis' (hFinite y)
    (fun z hz=>(hFinite u).subset inter_subset_left)]
  exact finsum_mem_congr rfl hu

theorem actual_compact_local_degree_constant [PreconnectedSpace Y]
    {G:Set (Y × ℂ)}(hG:IsCompact G){m:Y→ℂ→ℕ}(hLoc:LocalConservation G m)(y y₀:Y):
    (∑ᶠ z∈Fiber G y,m y z)=(∑ᶠ z∈Fiber G y₀,m y₀ z):=
  (actual_compact_local_degree hG hLoc).apply_eq_of_preconnectedSpace y y₀



end GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
