/- Assemble the actual finite disjoint QC fragments with their calibrated
global logarithmic lifts in the SAME order. This uses the literal
identity of each lift off its physical supporting set, not an argument
modulo the exponential deck. -/
module
public import GeneralMultibrot.ActualAKLSLogFragment

@[expose] public section
noncomputable section
open Set Topology Complex Function
open GeneralMultibrot.RigidityLocalQC
namespace GeneralMultibrot.ActualAKLSFiniteDisjointLogQC
set_option maxHeartbeats 2500000

theorem actual_finite_disjoint_log_QC_combination {m:ℕ}(V:Fin m→Set ℂ)
    (hDis:∀i j:Fin m,i≠j→Disjoint (V i) (V j))
    (D L:Fin m→ℂ→ℂ)(β:Fin m→NoWanderingDomains.BeltramiCoeff)
    (hD:∀i,NoWanderingDomains.IsQCAnalytic (D i) (β i))
    (hL:∀i,Continuous (L i))(hLE:∀i z,exp (L i z)=D i (exp z))
    (hOut:∀i,∀z∉V i,D i z=z)(hLOut:∀i,∀z:ℂ,exp z∉V i→L i z=z):
    ∃G M:ℂ→ℂ,∃bG:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic G bG∧Continuous M∧
      (∀z,exp (M z)=G (exp z))∧
      (∀i,EqOn G (D i) (V i))∧
      (∀i,∀z:ℂ,exp z∈V i→M z=L i z)∧
      (∀z∉⋃i,V i,G z=z)∧
      ∀z:ℂ,exp z∉⋃i,V i→M z=z:=by
  classical
  have hMap(i:Fin m):MapsTo (D i) (V i) (V i):=by
    intro z hz
    by_contra h
    have he:D i (D i z)=D i z:=hOut i _ h
    have he':D i z=z:=(hD i).1.1.injective he
    exact h (by rw [he'];exact hz)
  have hAll(s:Finset (Fin m)):
      ∃G M:ℂ→ℂ,∃bG:NoWanderingDomains.BeltramiCoeff,
        NoWanderingDomains.IsQCAnalytic G bG∧Continuous M∧
        (∀z,exp (M z)=G (exp z))∧
        (∀i∈s,EqOn G (D i) (V i))∧
        (∀i∈s,∀z:ℂ,exp z∈V i→M z=L i z)∧
        (∀z:ℂ,(∀i∈s,z∉V i)→G z=z)∧
        ∀z:ℂ,(∀i∈s,exp z∉V i)→M z=z:=by
    induction s using Finset.induction_on with
    | empty=>
      obtain ⟨b,hb⟩:=qc_affine (a:=1) one_ne_zero 0
      refine ⟨id,id,b,?_,continuous_id,fun _=>rfl,by simp,by simp,fun _ _=>rfl,fun _ _=>rfl⟩
      change NoWanderingDomains.IsQCAnalytic (fun z:ℂ=>z) b
      simpa only [one_mul,add_zero] using hb
    | @insert i s his ih=>
      obtain ⟨G,M,bG,hG,hM,hME,hEq,hLEq,hId,hLId⟩:=ih
      obtain ⟨bJ,hJ⟩:=qc_comp (hD i) hG
      let J:=D i ∘ G
      let ML:=L i ∘ M
      have hML:Continuous ML:=(hL i).comp hM
      have hMLE(z:ℂ):exp (ML z)=J (exp z):=by
        change exp (L i (M z))=D i (G (exp z))
        rw [hLE,hME]
      refine ⟨J,ML,bJ,hJ,hML,hMLE,?_,?_,?_,?_⟩
      · intro j hj z hz
        rcases Finset.mem_insert.1 hj with he|he
        · subst j
          have hIdz:G z=z:=hId z (fun u hu hv=>
            disjoint_left.1 (hDis i u (fun e=>his (e.symm ▸ hu))) hz hv)
          change D i (G z)=D i z;rw [hIdz]
        · have hNe:i≠j:=fun e=>his (e.symm ▸ he)
          have hDoff:D j z∉V i:=fun h=>disjoint_left.1 (hDis i j hNe) h (hMap j hz)
          change D i (G z)=D j z
          rw [hEq j he hz,hOut i _ hDoff]
      · intro j hj z hz
        rcases Finset.mem_insert.1 hj with he|he
        · subst j
          have hIdz:M z=z:=hLId z (fun u hu hv=>
            disjoint_left.1 (hDis i u (fun e=>his (e.symm ▸ hu))) hz hv)
          change L i (M z)=L i z;rw [hIdz]
        · have hNe:i≠j:=fun e=>his (e.symm ▸ he)
          have hDoff:exp (L j z)∉V i:=by
            rw [hLE]
            exact fun h=>disjoint_left.1 (hDis i j hNe) h (hMap j hz)
          change L i (M z)=L j z
          rw [hLEq j he z hz,hLOut i _ hDoff]
      · intro z hz
        change D i (G z)=z
        rw [hId z (fun j hj=>hz j (Finset.mem_insert_of_mem hj)),
          hOut i _ (hz i (Finset.mem_insert_self i s))]
      · intro z hz
        change L i (M z)=z
        rw [hLId z (fun j hj=>hz j (Finset.mem_insert_of_mem hj)),
          hLOut i _ (hz i (Finset.mem_insert_self i s))]
  obtain ⟨G,M,bG,hG,hM,hME,hEq,hLEq,hId,hLId⟩:=hAll Finset.univ
  exact ⟨G,M,bG,hG,hM,hME,fun i=>hEq i (Finset.mem_univ _),
    fun i=>hLEq i (Finset.mem_univ _),
    fun z hz=>hId z (fun i _ h=>hz (mem_iUnion.2 ⟨i,h⟩)),
    fun z hz=>hLId z (fun i _ h=>hz (mem_iUnion.2 ⟨i,h⟩))⟩

end GeneralMultibrot.ActualAKLSFiniteDisjointLogQC
