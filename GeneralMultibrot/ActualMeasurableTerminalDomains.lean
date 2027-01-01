/- Measurable actual terminal subsegment domains of harmonic route
classes. A terminal is characterized by no closed-island contact
between its time and the true first contact of its target island.
The 'a later contact exists' relation is a countable union of compact
closed time projections on rational subintervals. No last-exit-time
continuity, finite transverse critical values or regularity assumed. -/
module
public import GeneralMultibrot.ActualMeasurableFirstHitLabels
public import GeneralMultibrot.ActualRimRouteClassMeasurable

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.ActualMeasurableHittingTime
namespace GeneralMultibrot.ActualMeasurableTerminalDomains
set_option maxHeartbeats 8000000

/-- True closed contact event inside a fixed compact time window,
including arbitrary tangencies. -/
theorem actual_compact_time_contact_closed {Λ X:Type} [TopologicalSpace Λ] [TopologicalSpace X]
    {h:ℝ} {Γ:Λ×Icc (0:ℝ) h→X} (hΓ:Continuous Γ) {K:Set X} (hK:IsClosed K)
    (p q:ℝ):IsClosed {x:Λ|∃t:Icc (0:ℝ) h,p≤(t:ℝ)∧(t:ℝ)≤q∧Γ (x,t)∈K}:=by
  let A:Set (Λ×Icc (0:ℝ) h):={z|p≤((z.2: Icc (0:ℝ) h):ℝ)∧((z.2: Icc (0:ℝ) h):ℝ)≤q∧Γ z∈K}
  have hA:IsClosed A:=(isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
    ((isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).inter (hK.preimage hΓ))
  have hEq:{x:Λ|∃t:Icc (0:ℝ) h,p≤(t:ℝ)∧(t:ℝ)≤q∧Γ (x,t)∈K}=Prod.fst '' A:=by
    ext x;constructor
    · rintro ⟨t,hp,hq,hk⟩;exact ⟨(x,t),⟨hp,hq,hk⟩,rfl⟩
    · rintro ⟨⟨_,t⟩,⟨hp,hq,hk⟩,rfl⟩;exact ⟨t,hp,hq,hk⟩
  rw [hEq];exact isClosedMap_fst_of_compactSpace _ hA

/-- The event of a physical closed-island contact between current
real time t and a measurable end time D(x) is jointly measurable.
This includes every repeated visit, not merely open time passages. -/
theorem actual_future_contact_measurable {Λ X:Type} [TopologicalSpace Λ] [TopologicalSpace X]
    [MeasurableSpace Λ] [OpensMeasurableSpace Λ]
    {h:ℝ} {Γ:Λ×Icc (0:ℝ) h→X} (hΓ:Continuous Γ) {K:Set X} (hK:IsClosed K)
    {D:Λ→ℝ} (hD:Measurable D):
    MeasurableSet {p:Λ×ℝ|∃u:Icc (0:ℝ) h,p.2<(u:ℝ)∧(u:ℝ)<D p.1∧Γ (p.1,u)∈K}:=by
  let Contact (p q:ℚ):Set Λ:={x|∃t:Icc (0:ℝ) h,(p:ℝ)≤(t:ℝ)∧(t:ℝ)≤(q:ℝ)∧Γ (x,t)∈K}
  have hC(p q:ℚ):MeasurableSet (Contact p q):=(actual_compact_time_contact_closed hΓ hK p q).measurableSet
  let H(p q:ℚ):Set (Λ×ℝ):={z|z.2<(p:ℝ)∧(q:ℝ)<D z.1∧z.1∈Contact p q}
  have hH(p q:ℚ):MeasurableSet (H p q):=(measurableSet_lt measurable_snd measurable_const).inter
    ((measurableSet_lt measurable_const (hD.comp measurable_fst)).inter ((hC p q).preimage measurable_fst))
  have hEq:{p:Λ×ℝ|∃u:Icc (0:ℝ) h,p.2<(u:ℝ)∧(u:ℝ)<D p.1∧Γ (p.1,u)∈K}=⋃p:ℚ,⋃q:ℚ,H p q:=by
    ext z;constructor
    · rintro ⟨t,ht0,ht1,hKt⟩
      obtain ⟨p,hp0,hp1⟩:=exists_rat_btwn ht0
      obtain ⟨q,hq0,hq1⟩:=exists_rat_btwn ht1
      exact mem_iUnion.2 ⟨p,mem_iUnion.2 ⟨q,hp0,hq1,t,hp1.le,hq0.le,hKt⟩⟩
    · intro hz
      obtain ⟨p,hp⟩:=mem_iUnion.1 hz
      obtain ⟨q,hq⟩:=mem_iUnion.1 hp
      obtain ⟨t,ht0,ht1,hKt⟩:=hq.2.2
      exact ⟨t,hq.1.trans_le ht0,ht1.trans_lt hq.2.1,hKt⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun p=>MeasurableSet.iUnion fun q=>hH p q

/-- True terminal strip domain in the actual literal full Sys: every
physical open terminal segment is measured jointly in leaf parameter
and time, for any measurable selected class with fixed j-th label.
Uses true first contact from the full walk and absence of future
closed-island contact, not continuity of the prior departure time. -/
theorem actual_terminal_domain_measurable {Λ X Isl:Type} [TopologicalSpace Λ] [TopologicalSpace X] [T2Space X]
    [MeasurableSpace Λ] [OpensMeasurableSpace Λ] [Finite Isl]
    {A:Arch X Isl} (Z:Sys A Λ) {h:ℝ} (hh:0<h)
    (hWalk:∀x,Wk A (Z.v x) (Z.len x) (Z.γ x) (Z.c x) (Z.d x))
    (hEnds:∀x,Z.c x 0=0∧Z.d x (Z.len x-1)=h)
    (hΓ:Continuous (fun p:Λ×Icc (0:ℝ) h=>Z.γ p.1 p.2))
    (E:Set Λ) (hE:MeasurableSet E) {j:ℕ} (hj:1≤j) (J:Isl)
    (hHit:∀x∈E,Z.Hits x j) (hLabel:∀x∈E,Z.v x (Z.M x j)=some J):
    MeasurableSet {p:Λ×ℝ|p.1∈E∧p.2∈Ioo (Z.c p.1 (Z.M p.1 j-1)) (Z.d p.1 (Z.M p.1 j-1))}:=by
  classical
  let Γ:=fun p:Λ×Icc (0:ℝ) h=>Z.γ p.1 p.2
  let K:=⋃I:Isl,A.isle I
  have hK:IsClosed K:=isClosed_iUnion_of_finite (A.closed)
  obtain ⟨D,hD,hBounds,hMin,hAct,_⟩:=actual_measurable_minimum_contact hh.le hΓ (A.closed J)
  have hDJ(x:Λ)(hx:x∈E):D x=Z.d x (Z.M x j-1):=by
    have hM:0<Z.M x j:=hit_pos hj (hHit x hx).ex
    have hMlen:Z.M x j≤Z.len x:=by
      obtain ⟨n,hn,hcount⟩:=hHit x hx
      exact (hit_le hcount).trans hn
    have w:=hWalk x
    have hNew:∀k<Z.M x j,Z.v x k≠some J:=fun k hk he=>hit_ne hj (hHit x hx).ex hk (he.trans (hLabel x hx).symm)
    obtain ⟨I,hI,hMem⟩:=w.at_d hM hMlen
    have hEq:I=J:=Option.some.inj (hI.symm.trans (hLabel x hx))
    subst I
    have ht:Z.d x (Z.M x j-1)∈Icc (0:ℝ) h:=by
      have H:=w.c_last (n:=Z.M x j-1) (by omega)
      rw [←(hEnds x).1,←(hEnds x).2]
      exact ⟨H.1.trans (w.lt _ (by omega)).le,H.2⟩
    have hT:D x≤Z.d x (Z.M x j-1):=hMin x ⟨_,ht⟩ hMem
    obtain ⟨t,he,hMt⟩:=hAct x (by linarith [ht.2]:D x<h+1)
    have hDt:D x∈Icc (0:ℝ) h:=he.symm ▸ t.2
    have hDmem:Z.γ x (D x)∈A.isle J:=he.symm ▸ hMt
    refine minimum_time_first_vertex w hM hMlen (hLabel x hx) hNew ?_ hDmem ?_
    · simpa [(hEnds x).1,(hEnds x).2] using hDt
    · intro t ht hContact
      have ht':t∈Icc (0:ℝ) h:=by simpa [(hEnds x).1,(hEnds x).2] using ht
      exact hMin x ⟨t,ht'⟩ hContact
  let G:Λ×ℝ→X:=fun p=>Γ (p.1,projIcc 0 h hh.le p.2)
  have hGc:Continuous G:=hΓ.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))
  have hG(x:Λ)(t:ℝ)(ht:t∈Icc (0:ℝ) h):G (x,t)=Z.γ x t:=by
    change Z.γ x ((projIcc 0 h hh.le t:Icc (0:ℝ) h):ℝ)=Z.γ x t
    rw [projIcc_of_mem hh.le ht]
  let Future:Set (Λ×ℝ):={p|∃u:Icc (0:ℝ) h,p.2<(u:ℝ)∧(u:ℝ)<D p.1∧Γ (p.1,u)∈K}
  have hFuture:MeasurableSet Future:=actual_future_contact_measurable hΓ hK hD
  let Q:Set (Λ×ℝ):={p|p.1∈E∧0<p.2∧p.2<D p.1∧G p∉K∧p∉Future}
  have hQ:MeasurableSet Q:=(hE.preimage measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd (hD.comp measurable_fst)).inter
        ((hK.isOpen_compl.preimage hGc).measurableSet.inter hFuture.compl)))
  have hEq:Q={p:Λ×ℝ|p.1∈E∧p.2∈Ioo (Z.c p.1 (Z.M p.1 j-1)) (Z.d p.1 (Z.M p.1 j-1))}:=by
    ext p
    have hLocal(hx:p.1∈E):
        Z.c p.1 (Z.M p.1 j-1)∈Icc (0:ℝ) h∧Z.d p.1 (Z.M p.1 j-1)∈Icc (0:ℝ) h:=by
      have hM:0<Z.M p.1 j:=hit_pos hj (hHit p.1 hx).ex
      have hMlen:Z.M p.1 j≤Z.len p.1:=by obtain ⟨n,hn,hcount⟩:=hHit p.1 hx;exact (hit_le hcount).trans hn
      have w:=hWalk p.1
      have H:=w.c_last (n:=Z.M p.1 j-1) (by omega)
      have Hlt:=w.lt (Z.M p.1 j-1) (by omega:Z.M p.1 j-1<Z.len p.1)
      rw [←(hEnds p.1).1,←(hEnds p.1).2]
      exact ⟨⟨H.1,Hlt.le.trans H.2⟩,⟨H.1.trans Hlt.le,H.2⟩⟩
    constructor
    · rintro ⟨hx,ht0,htD,hNot,hNoFu⟩
      have hLoc:=hLocal hx
      have hDJ':D p.1=Z.d p.1 (Z.M p.1 j-1):=hDJ p.1 hx
      rw [hDJ'] at htD
      have w:Wk A (Z.v p.1) (Z.M p.1 j) (Z.γ p.1) (Z.c p.1) (Z.d p.1):=(hHit p.1 hx).wk hj
      have hN:Z.M p.1 j-1<Z.M p.1 j:=by have :=w.pos;omega
      obtain ⟨I,hI,hMI⟩:=w.mem_c _ hN
      have hContact:Z.γ p.1 (Z.c p.1 (Z.M p.1 j-1))∈K:=mem_iUnion.2 ⟨I,hMI⟩
      refine ⟨hx,?_ ,htD⟩
      by_contra! hle
      rcases hle.eq_or_lt with he|he
      · have ht:p.2∈Icc (0:ℝ) h:=he ▸ hLoc.1
        exact hNot (by rw [hG _ _ ht,he];exact hContact)
      · apply hNoFu
        exact ⟨⟨_,hLoc.1⟩,he,by rw [hDJ'];exact w.lt _ hN,hContact⟩
    · rintro ⟨hx,ht⟩
      have hLoc:=hLocal hx
      have hDJ':D p.1=Z.d p.1 (Z.M p.1 j-1):=hDJ p.1 hx
      have w:Wk A (Z.v p.1) (Z.M p.1 j) (Z.γ p.1) (Z.c p.1) (Z.d p.1):=(hHit p.1 hx).wk hj
      have ht':p.2∈Icc (0:ℝ) h:=⟨hLoc.1.1.trans ht.1.le,ht.2.le.trans hLoc.2.2⟩
      refine ⟨hx,hLoc.1.1.trans_lt ht.1,hDJ'.symm ▸ ht.2,?_ ,?_⟩
      · rw [hG _ _ ht'];intro hK';obtain ⟨I,hI⟩:=mem_iUnion.1 hK';exact w.free_last ht I hI
      · rintro ⟨u,hu,huD,hKu⟩
        obtain ⟨I,hI⟩:=mem_iUnion.1 hKu
        exact w.free_last ⟨ht.1.trans hu,hDJ' ▸ huD⟩ I hI
  rw [←hEq]
  exact hQ

end GeneralMultibrot.ActualMeasurableTerminalDomains
