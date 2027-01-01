/-  The genuine finite-label compactness conclusion of PieceQc.
It is enough to construct one subsequence transport to fixed
physical source and target pieces, with uniform local QC bounds
and uniform based endpoint bounds. This file proves the remaining
pigeonhole/composition step without assuming any global class
classification. -/
module
public import GeneralMultibrot.ActualB14PieceQcRelativeMaps
public import Mathlib.Data.Fintype.Pigeonhole
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualB14PieceQc
local notation "𝔻"=>ball (0:ℂ) 1

theorem actual_pieceqc_from_fixed_atlas_sequence
    {ι:Type*}[Finite ι]{r:ℝ}(hr:1<r)
    (A B:ℕ→MarkedRegion (ι:=ι) r)(P Q:Region (ι:=ι) r)
    (K M C D:ℝ)(F:∀n,RelativeMap (A n).toRegion P K)
    (G:∀n,RelativeMap (B n).toRegion Q M)
    (hA:∀n i,dd 0 ((F n).L ((A n).u i))≤C)
    (hB:∀n i,dd 0 ((G n).L ((B n).u i))≤D)
    (hEx:∀n,∃N:ℝ,∃H:RelativeMap (A n).toRegion (B n).toRegion N,
      ∀i,H.L ((A n).u i)=(B n).u i)
    (hNo:∀n:ℕ,∀N:ℝ,N≤n→¬∃H:RelativeMap (A n).toRegion (B n).toRegion N,
      ∀i,H.L ((A n).u i)=(B n).u i):False:=by
  classical
  let X:=fun i:ι=>{u:ℂ|‖u‖<1∧dd 0 u≤C∧P.p u=P.φ i 1}
  let Y:=fun i:ι=>{u:ℂ|‖u‖<1∧dd 0 u≤D∧Q.p u=Q.φ i 1}
  letI : ∀ i, Fintype (X i):=fun i=>(actual_bounded_disk_fiber_finite P.cover C (P.φ i 1)).fintype
  letI : ∀ i, Fintype (Y i):=fun i=>(actual_bounded_disk_fiber_finite Q.cover D (Q.φ i 1)).fintype
  have hr':1/r<1:=by rw[div_lt_iff₀ (zero_lt_one.trans hr)];simpa
  let α:ℕ→∀i:ι,X i:=fun n i=>⟨(F n).L ((A n).u i),
    mem_ball_zero_iff.1 ((F n).mL ((A n).um i)),hA n i,by
      rw[(F n).sqL _ ((A n).um i),(A n).proj i]
      exact (F n).collarH i 1 (by simpa using hr') (by simp)⟩
  let β:ℕ→∀i:ι,Y i:=fun n i=>⟨(G n).L ((B n).u i),
    mem_ball_zero_iff.1 ((G n).mL ((B n).um i)),hB n i,by
      rw[(G n).sqL _ ((B n).um i),(B n).proj i]
      exact (G n).collarH i 1 (by simpa using hr') (by simp)⟩
  let mark:ℕ→(∀i:ι,X i)×(∀i:ι,Y i):=fun n=>(α n,β n)
  obtain ⟨v,hv⟩:=Finite.exists_infinite_fiber mark
  obtain ⟨m,hm⟩:=hv.nonempty
  obtain ⟨N,H,hH⟩:=hEx m
  let L:=M*(M*(N*(K*K)))
  obtain ⟨J,hJ⟩:=exists_nat_gt L
  obtain ⟨n,hn,hnJ⟩:=(Set.infinite_coe_iff.mp hv).exists_gt J
  have he:mark n=mark m:=hn.trans hm.symm
  have hEqA:∀i,(F n).L ((A n).u i)=(F m).L ((A m).u i):=fun i=>
    congrArg (fun q=>(q.1 i:ℂ)) he
  have hEqB:∀i,(G n).L ((B n).u i)=(G m).L ((B m).u i):=fun i=>
    congrArg (fun q=>(q.2 i:ℂ)) he
  have hLE:L≤(n:ℝ):=hJ.le.trans (by exact_mod_cast hnJ.le)
  exact hNo n L hLE (actual_relative_map_from_same_transported_marks (F n) (F m) (G n) (G m) H
    (A n).um (B n).um (A m).um (B m).um hEqA hEqB hH)

end GeneralMultibrot.ActualB14PieceQc
