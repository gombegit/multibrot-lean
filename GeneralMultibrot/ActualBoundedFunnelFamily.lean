/- Simultaneous physical collars in a single genuine marked Sys.
Their disks are pairwise disjoint as actual subsets, rather than
choosing independent annular charts and presuming separation. -/
module
public import GeneralMultibrot.ActualExteriorScaleUpper
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.ActualPrimitiveFixedHeightCollar
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_sys_disjoint_uniform_collars {ι κ:Type}{Y:Set ℂ}{K:κ→Set ℂ}
    {F:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y F P h)(idx:κ→ι)(hIdx:Injective idx)
    (hK:∀i,IsCompact (K i))(hKc:∀i,IsPreconnected (K i))
    (hKf:∀i,IsPreconnected (K i)ᶜ)(hKn:∀i,(K i).Nontrivial)
    (hDis:Pairwise (Disjoint on K))(hY:∀i,Y⊆(K i)ᶜ)
    {φ θ:κ→ℂ→ℂ}(E:∀i,ExteriorPair (K i) (φ i) (θ i))
    (U:∀i,UniversalEnd Y (𝓝ˢ (K i)) (θ i) (P (idx i)) (h (idx i)))
    {y:ℝ}(hy:0<y)(hyh:∀i,y<h (idx i)/2)
    {L:ℝ}(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    let ε:=Real.exp (-(32*π*L^2/y+1))
    ∃D:κ→Set ℂ,
      (∀i,TauCeti.IsJordanDomain (D i)∧D i=K i∪P (idx i) '' S y∧
        (K i∪φ i '' {w:ℂ|1<‖w‖ ∧ ‖w‖<1+ε})⊆D i∧
        (∀p∈K i,∀t∈K i,∀q∉D i,dist p t*ε≤dist p q))∧
      Pairwise (Disjoint on D):=by
  let ε:=Real.exp (-(32*π*L^2/y+1))
  choose D hJ hDE hIn hDist using fun i=>actual_sys_uniform_physical_collar H (idx i)
    (hK i) (hKc i) (hKf i) (hKn i) (hY i) (E i) (U i) hy (hyh i) hL0 hL
  refine ⟨D,fun i=>⟨hJ i,hDE i,hIn i,hDist i⟩,?_⟩
  intro i j hij
  rw [Function.onFun, hDE i,hDE j,disjoint_left]
  intro z hz hz'
  rcases hz with hzi|⟨v,hv,rfl⟩
  · rcases hz' with hzj|⟨w,hw,rfl⟩
    · exact disjoint_left.1 (hDis hij) hzi hzj
    · exact hY i ((U j).af.maps ⟨hw.1,hw.2.trans ((hyh j).trans (half_lt_self (H.pos (idx j))))⟩) hzi
  · rcases hz' with hzj|⟨w,hw,he⟩
    · exact hY j ((U i).af.maps ⟨hv.1,hv.2.trans ((hyh i).trans (half_lt_self (H.pos (idx i))))⟩) hzj
    · exact hij (hIdx (actual_sys_half_distinct H ⟨hv.1,hv.2.trans (hyh i)⟩
        ⟨hw.1,hw.2.trans (hyh j)⟩ he.symm))

end GeneralMultibrot.ActualCircleEnergySeparation
