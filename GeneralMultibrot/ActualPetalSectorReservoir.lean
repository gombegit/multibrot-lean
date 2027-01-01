/- The genuine petal reservoir containing both the real compact
petal and its whole physical ray sheet. Connect each OTHER child
to the outside by its own actual closed landed ray. The resulting
obstacle is full; a sheet accumulating at the designated base
belongs to the same actual simply connected component. No local
connectivity of a compact petal is used. -/
module
public import GeneralMultibrot.CanonicalFanComponent
public import GeneralMultibrot.ActualFilledHostSection
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2500000

theorem actual_petal_sector_reservoir {ι:Type*}[Finite ι]
    {Ω Q S₀:Set ℂ}(hΩ:IsOpen Ω)(hΩb:IsBounded Ω)(hΩf:IsPreconnected Ωᶜ)
    (R:ι→Set ℂ)(hRc:∀i,IsClosed (R i))(hRp:∀i,IsPreconnected (R i))
    (hMeet:∀i,(R i∩Ωᶜ).Nonempty)
    {a:ℂ}(ha:a∈Q)(hQc:IsPreconnected Q)(hQ:Q⊆Ω\⋃i,R i)
    (hS:IsPreconnected S₀)(hS₀:S₀⊆Ω\⋃i,R i)(hA:a∈closure S₀):
    ∃W:Set ℂ,IsOpen W∧IsSimplyConnected W∧IsBounded W∧
      Q⊆W∧S₀⊆W∧W⊆Ω\⋃i,R i:=by
  let U:=Ω\⋃i,R i
  have hU:IsOpen U:=hΩ.sdiff (isClosed_iUnion_of_finite hRc)
  have hUb:IsBounded U:=hΩb.subset sdiff_subset
  have haU:a∈U:=hQ ha
  have hN:Ωᶜ.Nonempty:=by
    by_contra H
    have hEmpty:Ωᶜ=∅:=Set.not_nonempty_iff_eq_empty.mp H
    have he:Ω=univ:=by
      ext x;constructor
      · intro;exact mem_univ _
      · intro;by_contra hn
        have hx:x∈Ωᶜ:=hn
        rw[hEmpty] at hx
        exact hx
    exact NormedSpace.unbounded_univ ℝ ℂ (he ▸ hΩb)
  obtain ⟨v,hv⟩:=hN
  let F:Option ι→Set ℂ:=fun i=>i.elim Ωᶜ (fun j=>Ωᶜ∪R j)
  have hFp:∀i,IsPreconnected (F i):=by
    intro i
    cases i with
    | none=>exact hΩf
    | some j=>
      obtain ⟨x,hxR,hxΩ⟩:=hMeet j
      exact hΩf.union x hxΩ hxR (hRp j)
  have hEvery:∀i,v∈F i:=by intro i;cases i <;> simp[F,hv]
  have hEq:⋃i,F i=Uᶜ:=by
    ext z
    change z∈⋃i,F i↔z∉U
    constructor
    · intro hz hzU
      obtain ⟨i,hi⟩:=mem_iUnion.1 hz
      cases i with
      | none=>exact hi hzU.1
      | some j=>
        rcases hi with h|h
        · exact h hzU.1
        · exact hzU.2 (mem_iUnion.2 ⟨j,h⟩)
    · intro h
      by_cases hzΩ:z∈Ω
      · have hR:z∈⋃i,R i:=by by_contra hn;exact h ⟨hzΩ,hn⟩
        obtain ⟨j,hj⟩:=mem_iUnion.1 hR
        exact mem_iUnion.2 ⟨some j,Or.inr hj⟩
      · exact mem_iUnion.2 ⟨none,hzΩ⟩
  have hUf:IsPreconnected Uᶜ:=hEq ▸ isPreconnected_iUnion ⟨v,mem_iInter.2 hEvery⟩ hFp
  let W:=connectedComponentIn U a
  have hWo:IsOpen W:=hU.connectedComponentIn
  have haW:a∈W:=mem_connectedComponentIn haU
  have hQW:Q⊆W:=hQc.subset_connectedComponentIn ha hQ
  obtain ⟨z,hzS,hzW⟩:=mem_closure_iff_nhds.1 hA W (hWo.mem_nhds haW)
  have hSW:S₀⊆W:=by
    change S₀⊆connectedComponentIn U a
    rw[connectedComponentIn_eq hzS]
    exact hS.subset_connectedComponentIn hzW hS₀
  exact ⟨W,hWo,simply_connected_component_full_complement hU hUb hUf haU,
    hUb.subset (connectedComponentIn_subset _ _),hQW,hSW,connectedComponentIn_subset _ _⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
