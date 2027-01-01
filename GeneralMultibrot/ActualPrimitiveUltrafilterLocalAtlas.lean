/- Local finite atlas extraction. The model is fixed at y, while
the physical copies and their normalized germs vary arbitrarily.
Only ultrafilters whose model labels actually tend to y are tested,
so every elected chart may carry precisely y (not a nearby label). -/
module
public import GeneralMultibrot.ActualPrimitiveUltrafilterFiniteAtlas
public import Mathlib.Topology.MetricSpace.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace GeneralMultibrot.ActualPrimitiveUltrafilterLocalAtlas

theorem actual_local_finite_atlas_from_ultrafilters
    {A J Y:Type*}[PseudoMetricSpace Y](label:A→Y)(y:Y)(P:J→Set A)
    (hCover:∀l:Ultrafilter A,Tendsto label l (𝓝 y)→∃j:J,∀ᶠ x in l,x∈P j):
    ∃r>0,∃s:Finset J,∀x:A,dist (label x) y<r→∃j∈s,x∈P j:=by
  classical
  by_contra h
  push Not at h
  let D(r:ℝ):Set A:={x|dist (label x) y<r}
  let C:Set (Set A):=(range fun j:J=>(P j)ᶜ)∪{V|∃r>0,V=D r}
  have hSpec:∀T:Finset (Set A),(↑T:Set (Set A))⊆C→
      ∃s:Finset J,∃r>0,∀x:A,dist (label x) y<r→
        (∀j∈s,x∉P j)→x∈⋂₀(↑T:Set (Set A)):=by
    intro T
    induction T using Finset.induction_on with
    |empty=>
      intro _
      refine ⟨∅,1,one_pos,?_⟩
      simp
    |@insert V U hVU IH=>
      intro hT
      have hUC:(↑U:Set (Set A))⊆C:=fun W hW=>hT (Finset.mem_insert_of_mem hW)
      obtain ⟨s,r,hr,hs⟩:=IH hUC
      have hVC:V∈C:=hT (Finset.mem_insert_self V U)
      rcases hVC with ⟨j,hj⟩|⟨q,hq,hV⟩
      · refine ⟨insert j s,r,hr,?_⟩
        intro x hx hNot
        have hxU:=hs x hx (fun k hk=>hNot k (Finset.mem_insert_of_mem hk))
        refine mem_sInter.2 ?_
        intro W hW
        rcases Finset.mem_insert.1 hW with rfl|hWU
        · exact hj ▸ hNot j (Finset.mem_insert_self _ _)
        · exact mem_sInter.1 hxU _ hWU
      · refine ⟨s,min r q,lt_min hr hq,?_⟩
        intro x hx hNot
        have hxU:=hs x (hx.trans_le (min_le_left _ _)) hNot
        refine mem_sInter.2 ?_
        intro W hW
        rcases Finset.mem_insert.1 hW with rfl|hWU
        · rw[hV]
          exact hx.trans_le (min_le_right _ _)
        · exact mem_sInter.1 hxU _ hWU
  have hFIP:∀T:Finset (Set A),(↑T:Set (Set A))⊆C→(⋂₀(↑T:Set (Set A))).Nonempty:=by
    intro T hT
    obtain ⟨s,r,hr,hs⟩:=hSpec T hT
    obtain ⟨x,hx,hxNot⟩:=h r hr s
    exact ⟨x,hs x hx hxNot⟩
  obtain ⟨l,hl⟩:=Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty C hFIP
  have hlim:Tendsto label l (𝓝 y):=Metric.tendsto_nhds.2 (fun ε hε=>hl
    (Or.inr ⟨ε,hε,rfl⟩:D ε∈C))
  obtain ⟨j,hj⟩:=hCover l hlim
  have hn:∀ᶠ x in l,x∉P j:=hl (Or.inl (mem_range_self j):(P j)ᶜ∈C)
  obtain ⟨x, hx, hnx⟩ := (hj.and hn).exists
  exact hnx hx
end GeneralMultibrot.ActualPrimitiveUltrafilterLocalAtlas
