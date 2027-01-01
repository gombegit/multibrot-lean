/- Class-forward normalized terminal E comparison. The
unpatched actual original-plane comparison carries the true
corresponding physical cell. The patched normalized comparison
need only agree on the literal finite terminal path; it need
not carry the entire cell or the entire Julia continuum.
The true exterior prefix is transported in its fixed-end class,
not pointwise. -/
module
public import GeneralMultibrot.ActualB13TopologicalMarkedDiskClass
public import GeneralMultibrot.ActualB13LandedPrefixCmp
@[expose] public section
noncomputable section
open Set Topology Metric Function
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1700000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "cat"=>ActualB13LandedPathClass.join

theorem actual_patched_terminal_cell_Cmp {U V P:Set ℂ}{b b₀ a a':ℂ}
    (D:DiskCoordinates V b₀)(hb₀:b₀∈V)(J:ℂ≃ₜℂ)
    (G F:ℂ≃ₜℂ)(hCell:G '' U=J '' V)
    (hA:G a=a')(hB:G b=J b₀)
    (hSingle:(J '' V)∩P⊆{J b₀})
    {r r' g h:ℝ→ℂ}
    (gPath:LandedPath (U\{b}) a b g)
    (hPath:LandedPath ((J '' V)\{J b₀}) a' (J b₀) h)
    (hFix:EqOn F G (g '' I₁))
    (hJoin:r 1=g 0)
    (hArm:Lnd Pᶜ (F∘r) r'):
    Lnd Pᶜ (F∘cat r g) (cat r' h):=by
  have hp:EqOn (F∘g) (G∘g) I₁:=fun t ht=>hFix (mem_image_of_mem g ht)
  have hFg:LandedPath ((J '' V)\{J b₀}) a' (J b₀) (F∘g):=by
    refine ⟨F.continuous.comp_continuousOn gPath.1,?_,?_,?_⟩
    · intro t ht
      rw[hp (landed_sub ht)]
      have h:=gPath.2.1 ht
      refine ⟨hCell ▸ mem_image_of_mem G h.1,?_⟩
      intro he
      apply h.2
      exact mem_singleton_iff.2 (G.injective ((mem_singleton_iff.1 he).trans hB.symm))
    · rw[hp zI]
      change G (g 0)=a'
      rw[gPath.2.2.1,hA]
    · rw[hp oI]
      change G (g 1)=J b₀
      rw[gPath.2.2.2,hB]
  have hT:=actual_transported_one_mark_disk_class D hb₀ J hSingle hFg hPath
  rw[comp_join_eq]
  exact hArm.cat hT (congrArg F hJoin)

end GeneralMultibrot.ActualNormalizedFilledEnd
