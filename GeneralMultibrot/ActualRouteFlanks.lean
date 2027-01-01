/- Each actual marked route cell yields the exact PRel/LRel bundle
hypotheses for all genuine selected paths and any two true flanks.
Full and first hit indices of the actual walks are also exact. -/
module
public import GeneralMultibrot.ActualFullHarmonicRoutePartition
public import GeneralMultibrot.ActualBigMatchedHitCount

@[expose] public section
noncomputable section
open Set Function
open scoped Classical Finset
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.ActualFullHarmonicRoutePartition GeneralMultibrot.ActualBigMatchedHitCount
namespace GeneralMultibrot.ActualRouteFlanks
set_option maxHeartbeats 8000000

variable {Λ Isl:Type} {A:Arch ℂ Isl} {Z:Sys A Λ} {B:Rim A}
variable {k:ℕ} {I:Fin k→Isl} {Q:Fin k→Set Λ×Set Λ}

/-- Three actual leaves in the same marked cell and in strict boundary
coordinate order satisfy the full geometric flank relation at every
prefix. -/
theorem actual_route_cell_flank {f g₁ g₂:Λ} (hf:f∈routeCell Z B k I Q)
    (h₁:g₁∈routeCell Z B k I Q) (h₂:g₂∈routeCell Z B k I Q)
    (hL:Z.coord B g₁<Z.coord B f) (hR:Z.coord B f<Z.coord B g₂)
    {j:ℕ} (hj:1≤j) (hjk:j≤k):Z.Fl B j f g₁ g₂:=by
  have hne₁:g₁≠f:=fun e=>lt_irrefl _ (e ▸ hL)
  have hne₂:g₂≠f:=fun e=>lt_irrefl _ (e ▸ hR)
  have hne:g₁≠g₂:=fun e=>lt_irrefl _ (e ▸ hL.trans hR)
  have hP(t:ℕ)(ht:1≤t)(htj:t≤j):Z.PRel B t g₁ g₂:=by
    let i:Fin k:=⟨t-1,by omega⟩
    have e₁:=congrArg Prod.fst (congrFun h₁.2 i)
    have e₂:=congrArg Prod.fst (congrFun h₂.2 i)
    have he:Z.pcls B t g₁=Z.pcls B t g₂:=by
      simpa [routeTuple,i,Nat.sub_add_cancel ht] using e₁.trans e₂.symm
    exact ((Z.pcls_eq B).1 he).resolve_left hne
  have hLRel {x y:Λ}(hx:x∈routeCell Z B k I Q)(hy:y∈routeCell Z B k I Q)
      (hne':x≠y):Z.LRel B j x y:=by
    let i:Fin k:=⟨j-1,by omega⟩
    have e₁:=congrArg Prod.snd (congrFun hx.2 i)
    have e₂:=congrArg Prod.snd (congrFun hy.2 i)
    have he:Z.lcls B j x=Z.lcls B j y:=by
      simpa [routeTuple,i,Nat.sub_add_cancel hj] using e₁.trans e₂.symm
    exact ((Z.lcls_eq B).1 he).resolve_left hne'
  have hp:Z.PRel B j g₁ f:=by
    let i:Fin k:=⟨j-1,by omega⟩
    have e₁:=congrArg Prod.fst (congrFun h₁.2 i)
    have e₂:=congrArg Prod.fst (congrFun hf.2 i)
    have he:Z.pcls B j g₁=Z.pcls B j f:=by
      simpa [routeTuple,i,Nat.sub_add_cancel hj] using e₁.trans e₂.symm
    exact ((Z.pcls_eq B).1 he).resolve_left hne₁
  exact ⟨hP,hLRel h₁ hf hne₁,hLRel h₂ hf hne₂,hp.same,hL,hR⟩

/-- Actual target first-hit occurs exactly at the full terminal walk
when the target was not touched earlier. -/
theorem actual_route_full_last_hit {x:Λ} (hx:x∈routeCell Z B k I Q) (hk:1≤k)
    {J:Isl} (hJ:Z.v x (Z.len x)=some J)
    (hNo:∀n<Z.len x,Z.v x n≠some J):Z.M x k=Z.len x:=by
  have hCount:#(met (Z.v x) (Z.len x))=k+1:=by
    have h₁: k+1≤#(met (Z.v x) (Z.len x)):=(hits_iff_card Z x k).1 hx.1.1
    have h₂:¬k+2≤#(met (Z.v x) (Z.len x)):=(hits_iff_card Z x (k+1)).not.1 hx.1.2.1
    omega
  have hLE:Z.M x k≤Z.len x:=hit_le hCount.ge
  by_contra! he
  have he':Z.M x k<Z.len x:=lt_of_le_of_ne hLE he
  have hC:#(met (Z.v x) (Z.M x k))=k+1:=card_hit hx.1.1.ex
  have hmem:J∈met (Z.v x) (Z.len x):=mem_met.2 ⟨_,le_rfl,hJ⟩
  have hNot:J∉met (Z.v x) (Z.M x k):=by
    rintro hm; obtain ⟨n,hn,hv⟩:=mem_met.1 hm;exact hNo n (hn.trans_lt he') hv
  have hEq:met (Z.v x) (Z.M x k)=met (Z.v x) (Z.len x):=Finset.eq_of_subset_of_card_le (met_mono (Z.v x) hLE) (by rw [hCount,hC])
  exact hNot (hEq.symm ▸ hmem)

/-- The first true terminal segment always starts at index 0: before
the first new island there cannot be a repeated visit to the outer
island. -/
theorem actual_first_hit_index_one (x:Λ) (hH:Z.Hits x 1):Z.M x 1=1:=by
  have w:=hH.wk (by decide:1≤1)
  have hpos:0<Z.M x 1:=w.pos
  by_contra! he
  have hM:1<Z.M x 1:=by omega
  obtain ⟨R,hR,hMemR⟩:=w.mem_c 0 hpos
  obtain ⟨J,hJ,hMemJ⟩:=w.mem_d 0 hpos
  have hArr:=actual_walk_interior_arrival w (by decide:0<1) hM
  have hRJ:R≠J:=fun e=>w.noret _ hArr J hMemJ (e ▸ hR)
  have hCount:2≤#(met (Z.v x) 1):=Finset.one_lt_card.2 ⟨R,mem_met.2 ⟨0,by decide,hR⟩,
    J,mem_met.2 ⟨1,le_rfl,hJ⟩,hRJ⟩
  exact not_lt_of_ge (hit_le hCount) hM

end GeneralMultibrot.ActualRouteFlanks
