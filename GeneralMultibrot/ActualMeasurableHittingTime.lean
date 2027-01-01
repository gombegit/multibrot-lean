/- Actual minimum hitting times of a jointly continuous compact-time
physical leaf family and a closed physical island are measurable.
This avoids postulating transverse first-hit order continuity,
and also covers boundary tangencies and repeated visits. -/
module
public import GeneralMultibrot.ActualPlanarHarmonicSys
public import GeneralMultibrot.ActualFiniteIslandWalk
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
open GeneralMultibrot.RouteOrder GeneralMultibrot.ActualClosedHarmonicStrip
open GeneralMultibrot.ActualPlanarHarmonicSys GeneralMultibrot.ActualFiniteIslandWalk
namespace GeneralMultibrot.ActualMeasurableHittingTime
set_option maxHeartbeats 6000000

/-- Minimize true physical contact times on a compact time interval,
with the sentinel h+1 when there is no hit. Every closed sublevel
is the projection of a genuine compact-time closed condition. -/
theorem actual_measurable_minimum_contact {Λ Y:Type} [TopologicalSpace Λ] [TopologicalSpace Y]
    [MeasurableSpace Λ] [OpensMeasurableSpace Λ] {h:ℝ} (hh:0≤h)
    {Γ:Λ×Icc (0:ℝ) h→Y} (hΓ:Continuous Γ) {K:Set Y} (hK:IsClosed K):
    ∃T:Λ→ℝ,Measurable T∧
      (∀x,0≤T x∧T x≤h+1)∧
      (∀x,∀t:Icc (0:ℝ) h,Γ (x,t)∈K→T x≤(t:ℝ))∧
      (∀x,T x<h+1→∃t:Icc (0:ℝ) h,T x=t∧Γ (x,t)∈K)∧
      (∀c:ℝ,IsClosed (T ⁻¹' Iic c)):=by
  let C (x:Λ):Set (Icc (0:ℝ) h):={t|Γ (x,t)∈K}
  let L (x:Λ):Set ℝ:=(Subtype.val '' C x)∪{h+1}
  have hC(x:Λ):IsClosed (C x):=hK.preimage (hΓ.comp (continuous_const.prodMk continuous_id))
  have hLc(x:Λ):IsCompact (L x):=
    ((isCompact_univ.of_isClosed_subset (hC x) (subset_univ _)).image continuous_subtype_val).union isCompact_singleton
  have hLn(x:Λ):(L x).Nonempty:=⟨h+1,Or.inr rfl⟩
  let T (x:Λ):ℝ:=sInf (L x)
  have hMem(x:Λ):T x∈L x:=(hLc x).sInf_mem (hLn x)
  have hLe(x:Λ)(y:ℝ)(hy:y∈L x):T x≤y:=csInf_le (hLc x).bddBelow hy
  have hBounds(x:Λ):0≤T x∧T x≤h+1:=by
    refine ⟨?_,hLe _ _ (Or.inr rfl)⟩
    rcases hMem x with ⟨s,hs,he⟩|he
    · exact he ▸ s.2.1
    · rw [he];linarith
  have hHit(x:Λ)(t:Icc (0:ℝ) h)(hkt:Γ (x,t)∈K):T x≤(t:ℝ):=hLe _ _ (Or.inl ⟨t,hkt,rfl⟩)
  have hActual(x:Λ)(ht:T x<h+1):∃t:Icc (0:ℝ) h,T x=t∧Γ (x,t)∈K:=by
    rcases hMem x with ⟨t,ht',he⟩|he
    · exact ⟨t,he.symm,ht'⟩
    · exact False.elim (ht.ne he)
  have hClosed(c:ℝ):IsClosed (T ⁻¹' Iic c):=by
    by_cases hc:h+1≤c
    · have he:T ⁻¹' Iic c=univ:=eq_univ_of_forall fun x=>(hBounds x).2.trans hc
      rw [he];exact isClosed_univ
    · have hcl:c<h+1:=lt_of_not_ge hc
      let P:Set (Λ×Icc (0:ℝ) h):={p|Γ p∈K∧((p.2: Icc (0:ℝ) h):ℝ)≤c}
      have hp:IsClosed P:=(hK.preimage hΓ).inter (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
      have he:T ⁻¹' Iic c=Prod.fst '' P:=by
        ext x;constructor
        · intro hx
          have hxc:T x≤c:=hx
          obtain ⟨t,he,hkt⟩:=hActual x (hxc.trans_lt hcl)
          exact ⟨(x,t),⟨hkt,he ▸ hxc⟩,rfl⟩
        · rintro ⟨⟨x',t⟩,ht,rfl⟩
          exact (hHit x' t ht.1).trans ht.2
      rw [he];exact isClosedMap_fst_of_compactSpace P hp
  refine ⟨T,measurable_of_Iic (fun c=>(hClosed c).measurableSet),hBounds,hHit,hActual,hClosed⟩

/-- The actual harmonic strip gives the required jointly continuous
compact-time leaf family (including both physical endpoints). -/
theorem closed_leaf_joint_continuous {F:ℂ→ℂ} {h:ℝ}
    (hF:ContinuousOn F (closedStrip h)):
    Continuous (fun p:↥(Ico (0:ℝ) 1)×↥(Icc (0:ℝ) h)=>closedLeaf F h p.1 p.2):=by
  let L:↥(Ico (0:ℝ) 1)×↥(Icc (0:ℝ) h)→ℂ:=fun p=>((h-(p.2:ℝ):ℝ):ℂ)+((p.1:ℝ):ℂ)*Complex.I
  have hLc:Continuous L:=by unfold L;fun_prop
  change Continuous (F ∘ L)
  apply hF.comp_continuous hLc
  intro p
  change 0≤(((h-(p.2:ℝ):ℝ):ℂ)+((p.1:ℝ):ℂ)*Complex.I).re∧(((h-(p.2:ℝ):ℝ):ℂ)+((p.1:ℝ):ℂ)*Complex.I).re≤h
  simp
  constructor <;> linarith [p.2.2.1,p.2.2.2]

/-- First visited vertex of a true Wk equals the actual minimum
physical hitting time: no earlier contact can be omitted by its
walk labels. -/
theorem minimum_time_first_vertex {Y Isl:Type} [TopologicalSpace Y] {A:Arch Y Isl}
    {v:ℕ→Option Isl} {m:ℕ} {γ:ℝ→Y} {c d:ℕ→ℝ} (w:Wk A v m γ c d)
    {J:Isl} {n:ℕ} (hn:0<n) (hnm:n≤m) (hv:v n=some J)
    (hNew:∀k<n,v k≠some J) {t:ℝ} (ht:t∈Icc (c 0) (d (m-1)))
    (hMem:γ t∈A.isle J)
    (hMin:∀y∈Icc (c 0) (d (m-1)),γ y∈A.isle J→t≤y):
    t=d (n-1):=by
  obtain ⟨J',hv',hm⟩:=w.at_d hn hnm
  have he:J'=J:=Option.some.inj (hv'.symm.trans hv)
  have hM:γ (d (n-1))∈A.isle J:=he ▸ hm
  have hSub:=w.c_last (n:=n-1) (by omega: n-1<m)
  have hTle:t≤d (n-1):=hMin _ ⟨hSub.1.trans (w.lt _ (by omega)).le,hSub.2⟩ hM
  obtain ⟨k,hkm,hvk,_,hd,_⟩:=w.visit ht hMem
  have hk:n≤k:=by by_contra! hlt;exact hNew k hlt hvk
  have hk0:0<k:=hn.trans_le hk
  have hd':d (k-1)≤t:=hd hk0
  have hTge:d (n-1)≤t:=(w.d_mono (by omega:n-1≤k-1) (by omega:k-1<m)).trans hd'
  exact le_antisymm hTle hTge

end GeneralMultibrot.ActualMeasurableHittingTime
