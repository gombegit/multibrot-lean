/- Open ordinary equipotential domains are genuinely connected and
full, as unions of the already checked compact ordinary disks. -/
module
public import GeneralMultibrot.ActualClosedOrdinaryDisk
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_round_inside_preconnected {K:Set ℂ}{φ θ:ℂ→ℂ}
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKn:K.Nonempty)
    (E:ExteriorPair K φ θ){R:ℝ}(hR:1<R):
    IsPreconnected (roundInside K θ R):=by
  let I:=Ioo (1:ℝ) R
  let D:↥I→Set ℂ:=fun r=>closedOrdinaryDisk K θ (r:ℝ)
  have hEq:roundInside K θ R=⋃r:↥I,D r:=by
    rw [ordinaryNorm_roundInside_eq hR]
    ext z;constructor
    · intro hz
      let a:=ordinaryNorm K θ z
      have ha1:1≤a:=ordinaryNorm_ge_one E z
      have haR:a<R:=hz
      let r:ℝ:=(a+R)/2
      have hr:r∈I:=⟨by dsimp[r];linarith,by dsimp[r];linarith⟩
      exact mem_iUnion.2 ⟨⟨r,hr⟩,show a≤r by dsimp[r];linarith⟩
    · intro hz; obtain ⟨r,hr⟩:=mem_iUnion.1 hz
      exact (show ordinaryNorm K θ z≤(r:ℝ) from hr).trans_lt r.2.2
  have H:∀r:↥I,IsPreconnected (D r):=fun r=>
    (actual_closed_ordinary_disk hK hKc hKn E r.2.1).2.1
  obtain ⟨p,hp⟩:=hKn
  have hpD:∀r:↥I,p∈D r:=fun r=>(actual_closed_ordinary_disk hK hKc ⟨p,hp⟩ E r.2.1).2.2 hp
  rw [hEq]
  exact isPreconnected_iUnion ⟨p,mem_iInter.2 hpD⟩ H

end GeneralMultibrot.ActualCircleEnergySeparation
