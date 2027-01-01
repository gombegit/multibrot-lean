/-
Private general-degree Multibrot.
Canonical measured finite strip family on every bounded simply connected
physical domain with p≥2 disjoint nontrivial compact full connected
continua removed. All annular covers, correct end marking, compact
exhaustion, core area and incidence deficits are conclusions. No local
connectivity of the continua or outer boundary assumed, and no degree-two
dynamical assumption.
-/
module
public import GeneralMultibrot.CanonicalActualOuterEnd
public import GeneralMultibrot.CanonicalPhysicalDiagram

@[expose] public section
open Set Filter Topology Complex Metric Function Bornology MeasureTheory
open scoped Real ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalCoreArea

/-- Removing all actual pairwise disjoint full compact continua from
a bounded simply connected planar domain preserves connectedness. -/
theorem physical_domain_preconnected {p : ℕ} {U : Set ℂ} {K : Fin p→Set ℂ}
    (L : PhysicalHoles U K) (hUs : IsSimplyConnected U)
    (hconn : ∀ i,IsPreconnected (K i)) (hfull : ∀ i,IsPreconnected (K i)ᶜ)
    (hn : ∀ i,(K i).Nontrivial) :
    IsPreconnected (physicalDomain U K) := by
  classical
  have key (s : Finset (Fin p)) : IsPreconnected (U\⋃ i∈s,K i) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa using hUs.isPathConnected.isConnected.isPreconnected
    | insert j s hj ih =>
      obtain ⟨φ,θ,E⟩ := exterior_pair_exists (L.compact j) (hconn j) (hfull j) (hn j)
      have hO : IsOpen (U\⋃ i∈s,K i) :=
        L.openU.sdiff (isClosed_biUnion_finset fun i hi=>(L.compact i).isClosed)
      have hKO : K j⊆U\⋃ i∈s,K i := fun z hz=>⟨L.sub j hz,by
        intro hzi0
        obtain ⟨i,hi⟩ := mem_iUnion.mp hzi0
        obtain ⟨hi',hzi⟩ := mem_iUnion.mp hi
        exact disjoint_left.mp (L.disj j i (fun e=>hj (e ▸ hi'))) hz hzi⟩
      have H := E.conn_sdiff (L.compact j).isClosed hO ih hKO
      convert H using 1
      rw [Finset.set_biUnion_insert,union_comm,← sdiff_sdiff_left]
  simpa [physicalDomain] using key Finset.univ

theorem physical_domain_nonempty {p : ℕ} {U : Set ℂ} {K : Fin p→Set ℂ}
    (L : PhysicalHoles U K) (hUb : IsBounded U)
    (hn : ∀ i,(K i).Nontrivial) : (physicalDomain U K).Nonempty := by
  classical
  by_contra h
  have hEq : U=⋃ i,K i := by
    refine subset_antisymm ?_ (iUnion_subset L.sub)
    intro z hz
    by_contra hK
    exact h ⟨z,⟨hz,hK⟩⟩
  have hC : IsCompact U := hEq ▸ isCompact_iUnion L.compact
  have hcl : IsClopen U := ⟨hC.isClosed,L.openU⟩
  have hu : U.Nonempty := by
    obtain ⟨z,hz⟩ := (hn ⟨0,by have := L.two; omega⟩).nonempty
    exact ⟨z,L.sub _ hz⟩
  rcases isClopen_iff.mp hcl with he|he
  · exact hu.ne_empty he
  · exact NormedSpace.unbounded_univ ℝ ℂ (he ▸ hUb)

/-- All true global universal annular end charts, physical exhaustions and
signed derivative-log monodromies of the actual exterior. -/
theorem actual_physical_end_system {p : ℕ} {U : Set ℂ} {K : Fin p→Set ℂ}
    (L : PhysicalHoles U K) (hUb : IsBounded U) (hUs : IsSimplyConnected U)
    (hconn : ∀ i,IsPreconnected (K i)) (hfull : ∀ i,IsPreconnected (K i)ᶜ)
    (hn : ∀ i,(K i).Nontrivial) :
    ∃ (P : Option (Fin p)→ℂ→ℂ) (h : Option (Fin p)→ℝ),
      Sys (physicalDomain U K) (physicalF U K) P h ∧
      IsPreconnected (physicalDomain U K) ∧
      EndExhaustion (U:=U) (K:=K) P h ∧ Turn (P none) (h none) 1 ∧
      ∀ i,Turn (P (some i)) (h (some i)) (-1) := by
  classical
  let Y := physicalDomain U K
  have hY := L.openDomain
  have hYb : IsBounded Y := hUb.subset sdiff_subset
  have hYc := physical_domain_preconnected L hUs hconn hfull hn
  have hYne := physical_domain_nonempty L hUb hn
  obtain ⟨y,hy⟩ := hYne
  obtain ⟨q,D,_,qs⟩ := bounded_cover hY hYb hYc hy
  have inner (i : Fin p) : ∃ P h, AF Y (𝓝ˢ (K i)) P h ∧
      (∀ t>0,∃ O∈𝓝ˢ (K i),O∩Y⊆P '' GeneralMultibrot.CanonicalQuadCore.S (min t h)) ∧
      Turn P h (-1) := by
    have hYK : Y⊆(K i)ᶜ := fun z hz hk=>hz.2 (mem_iUnion.mpr ⟨i,hk⟩)
    let O := U\⋃ j∈Finset.univ.filter (·≠i),K j
    have hO : IsOpen O := L.openU.sdiff
      (isClosed_biUnion_finset fun j _=>(L.compact j).isClosed)
    have hKO : K i⊆O := fun z hz=>⟨L.sub i hz,by
      intro hzj0
      obtain ⟨j,hj⟩ := mem_iUnion.mp hzj0
      obtain ⟨hj',hzj⟩ := mem_iUnion.mp hj
      exact disjoint_left.mp (L.disj i j (fun e=>(Finset.mem_filter.mp hj').2 e.symm)) hz hzj⟩
    have hOY : O\K i⊆Y := fun z hz => ⟨hz.1.1,by
      intro hzj0
      obtain ⟨j,hzj⟩ := mem_iUnion.mp hzj0
      by_cases he : j=i
      · exact hz.2 (he ▸ hzj)
      · exact hz.1.2 (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,hzj⟩⟩)⟩
    exact actual_inner_end (L.compact i) (hconn i) (hfull i) (hn i) hY hYK hYb
      ⟨O,hO,hKO,hOY⟩ D qs
  choose Pi hi hAi hOi hTi using inner
  let i₀ : Fin p := ⟨0,by have := L.two; omega⟩
  obtain ⟨P₀,h₀,A₀,O₀,T₀⟩ := actual_outer_end L.openU hUb hUs
    (L.compact i₀) (hconn i₀) (hfull i₀) (hn i₀)
    (isCompact_iUnion L.compact) (subset_iUnion K i₀) (iUnion_subset L.sub) hYc ⟨y,hy⟩
  let P : Option (Fin p)→ℂ→ℂ := fun e=>e.elim P₀ Pi
  let h : Option (Fin p)→ℝ := fun e=>e.elim h₀ hi
  have A : ∀ e, AF Y (physicalF U K e) (P e) (h e) := by
    rintro (_|i)
    · exact A₀
    · exact hAi i
  have Sy := L.sys A
  refine ⟨P,h,Sy,hYc,?_,T₀,hTi⟩
  refine ⟨?_,?_⟩
  · intro t ht
    obtain ⟨O,hO,hO'⟩ := O₀ t ht
    obtain ⟨C,hCU,hCc,hCO⟩ := hO
    refine ⟨C,hCU,hCc,fun z hz=>?_⟩
    have he := hO' ⟨hCO hz.2,hz.1⟩
    exact (image_mono (GeneralMultibrot.CanonicalQuadCore.S_mono (min_le_left _ _))) he
  · intro i t ht
    obtain ⟨O,hO,hO'⟩ := hOi i t ht
    obtain ⟨V,hVo,hKV,hVO⟩ := mem_nhdsSet_iff_exists.mp hO
    refine ⟨V,hVo,hKV,fun z hz=>?_⟩
    have he := hO' ⟨hVO hz.1,hz.2⟩
    exact (image_mono (GeneralMultibrot.CanonicalQuadCore.S_mono (min_le_left _ _))) he

/-- Actual finite measured canonical diagram of every bounded simply
connected physical p-hole plane domain, p≥2. The universal end charts,
their existence and marking, core area, genuine disjointness and the
cardinality and incidence deficits are conclusions. Every width >2
ideal class occurs in the complete finite list; at most 3p retained
arcs have total capacity deficit at most 53p. -/
theorem actual_physical_finite_diagram {p : ℕ} {U : Set ℂ} {K : Fin p→Set ℂ}
    (L : PhysicalHoles U K) (hUb : IsBounded U) (hUs : IsSimplyConnected U)
    (hconn : ∀ i,IsPreconnected (K i)) (hfull : ∀ i,IsPreconnected (K i)ᶜ)
    (hn : ∀ i,(K i).Nontrivial) :
    ∃ (P : Option (Fin p)→ℂ→ℂ) (h : Option (Fin p)→ℝ)
      (A : Sys (physicalDomain U K) (physicalF U K) P h)
      (m : ℕ) (B : Fin m→Arc P h) (D : MeasuredCanonicalFamily A B)
      (J : Finset (Fin m)),
      J.card≤3*p ∧
      (∀ a b,a≠b→¬(B a).Rel A.pos (B b)) ∧
      (∀ b : Arc P h,2<b.wid→∃ i,b.Rel A.pos (B i)) ∧
      (∀ e,∑ k∈J,incid B k e*D.X k≤1/h e) ∧
      ∑ e,(1/h e-∑ k∈J,incid B k e*D.X k)≤53*p := by
  obtain ⟨P,h,A,hc,E,hO,hI⟩ := actual_physical_end_system L hUb hUs hconn hfull hn
  obtain ⟨m,B,D,J,hcard,hneq,hcomplete,hinc,herr⟩ :=
    physical_finite_diagram L A hc E hO hI
  exact ⟨P,h,A,m,B,D,J,hcard,hneq,hcomplete,hinc,herr⟩

end GeneralMultibrot.CanonicalFullContinuum
