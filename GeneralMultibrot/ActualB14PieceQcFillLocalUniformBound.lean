/-  Uniform local QC control for the actual filled-piece map.
The parent piece, child local map, or exterior chart applies on
an open neighborhood; the bound does not compound with depth. -/
module
public import GeneralMultibrot.ActualB14PieceQcFillRoundPiece
@[expose] public section
noncomputable section
open Set Function Topology Metric Filter Complex
open GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 3500000
variable {ι:Type*}[Fintype ι]{r K:ℝ}(P Q:RoundAtlas ι r)

theorem actual_child_mapping_from_outer_coordinate (hr:1<r)(A B J:ℂ≃ₜℂ)
    (hJ:∀z,1/r<‖A z‖→J z=B.symm (A z))
    (hI:∀z,1/r<‖B z‖→J.symm z=A.symm (B z)):
    MapsTo J {z:ℂ|‖A z‖<1} {z:ℂ|‖B z‖<1}∧
    MapsTo J.symm {z:ℂ|‖B z‖<1} {z:ℂ|‖A z‖<1}:=by
  have hr':1/r<1:=by rw[div_lt_iff₀ (zero_lt_one.trans hr)];simpa
  constructor
  · intro z hz
    change ‖B (J z)‖ < 1
    by_contra! he
    have h:=hI (J z) (hr'.trans_le he)
    rw[J.symm_apply_apply] at h
    have h':A z=B (J z):=(congrArg A h).trans (A.apply_symm_apply _)
    rw[←h'] at he
    exact (not_lt_of_ge he) hz
  · intro z hz
    change ‖A (J.symm z)‖ < 1
    by_contra! he
    have h:=hJ (J.symm z) (hr'.trans_le he)
    rw[J.apply_symm_apply] at h
    have h':B z=A (J.symm z):=(congrArg B h).trans (B.apply_symm_apply _)
    rw[←h'] at he
    exact (not_lt_of_ge he) hz

theorem actual_fill_round_piece_local_bound (hr:1<r){A B:Region (ι:=Option ι) r}(D:RelativeMap A B K)
    (hA:A.O=pieDomain P.A P.B r)
    (J:ι→ℂ≃ₜℂ)(H:ℂ≃ₜℂ)
    (hCore:EqOn H D.H A.O)
    (hExt:∀z,1≤‖P.A z‖→H z=patchOuter P Q z)
    (hChild:∀i,EqOn H (J i) {z:ℂ|‖P.B i z‖<1})
    {V:Set ℂ}
    (hExtQC:∀z∈V,1<‖P.A z‖→BoundedLocalQC (patchOuter P Q) z K)
    (hChildQC:∀i z,‖P.B i z‖<1→BoundedLocalQC (J i) z K):
    ∀z∈V,BoundedLocalQC H z K:=by
  intro z hz
  by_cases h1:1<‖P.A z‖
  · have hO:IsOpen {z:ℂ|1<‖P.A z‖}:=isOpen_lt continuous_const P.A.continuous.norm
    exact (hExtQC z hz h1).congr (eventually_of_mem (hO.mem_nhds h1) (fun x hx=>(hExt x hx.le).symm))
  · by_cases h2:∃i,‖P.B i z‖<1
    · obtain ⟨i,hi⟩:=h2
      have hO:IsOpen {z:ℂ|‖P.B i z‖<1}:=isOpen_lt (P.B i).continuous.norm continuous_const
      exact (hChildQC i z hi).congr (eventually_of_mem (hO.mem_nhds hi) (fun x hx=>(hChild i hx).symm))
    · have hr':1/r<1:=by rw[div_lt_iff₀ (zero_lt_one.trans hr)];simpa
      have hzA:z∈A.O:=hA.symm ▸ (show z∈pieDomain P.A P.B r from
        ⟨(le_of_not_gt h1).trans_lt hr,fun i=>hr'.trans_le (le_of_not_gt (fun he=>h2 ⟨i,he⟩))⟩)
      exact (D.qH z hzA).congr (eventually_of_mem (A.opn.mem_nhds hzA) (fun x hx=>(hCore hx).symm))

end GeneralMultibrot.ActualB14PieceQc
