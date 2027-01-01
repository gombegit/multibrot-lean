/- True absolute phase root, using the actual shorter-period
uniqueness of an earlier Level, not an identification of the
relative and absolute normalizing charts. The Level is only a
proof comparator on the same physical little fill; original
Fat packet, chosen canonical classes and all metric data stay
unchanged. -/
module
public import GeneralMultibrot.ActualDLCellLevelAnchor
public import GeneralMultibrot.ActualDLOriginalFatStagePacket
public import GeneralMultibrot.ActualMultiStarTrimmedLocalGap
@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLCellLevelAnchor
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualMultiStarTrimmedLocalGap
open GeneralMultibrot.RepellingLandingMotion
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment

theorem actual_H4_absolute_short_phase_root {d p q r:ℕ}{hd:2≤d}{c:ℂ}
    {O:MarkedReturnData d p c}{N:MarkedReturnData d (p*q) c}
    (F:OriginalFatStagePacket (hd:=hd) O N)
    {x:ℂ}{A B:ℝ}(L:Level (n:=p) hd c x A B (criticalIter d c ''littleFill O.L))
    (hc:c∈multibrotSet d)(k:Fin p){z:ℂ}
    (hr:0<r)(hrp:r<p)(hz:z∈(F.C k).K)(hShort:(criticalIter d c)^[r] z=z):
    z=(F.C k).H.symm F.β:=by
  let f:=criticalIter d c
  let k₀:Fin p:=⟨0,L.pos⟩
  have hβK:F.β∈filledJuliaSet d F.a:=periodicPoint_bounded_orbit ⟨one_pos,F.βfix⟩
  have hOldK:F.oldy∈(F.C k₀).K:=by
    obtain ⟨w,hw,he⟩:=((F.C k₀).Himg.symm ▸ hβK : F.β∈(F.C k₀).H ''(F.C k₀).K)
    have h:(F.C k₀).H.symm F.β= w:=by rw [←he,(F.C k₀).H.symm_apply_apply]
    have he':F.oldy=w:=by simpa [k₀] using ((F.βphysical k₀).symm.trans h)
    exact he'.symm ▸ hw
  have hOldBase:F.oldy∈f ''littleFill O.L:=by simpa [F.material,k₀] using hOldK
  have hOldEq:F.oldy=x:=actual_level_earlier_fixed_unique hc L F.oldPer.1 F.oldSmaller hOldBase F.oldPer.periodic.2
  have hOldFix:f^[p] F.oldy=F.oldy:=by
    have hPer:f^[F.oldPeriod] (f^[p] F.oldy)=f^[p] F.oldy:=by
      rw [←iterate_add_apply,Nat.add_comm,iterate_add_apply,show f^[F.oldPeriod] F.oldy=F.oldy from F.oldPer.periodic.2]
    have he:=actual_level_earlier_fixed_unique hc L F.oldPer.1 F.oldSmaller
      (L.invariant hOldBase) hPer
    exact he.trans hOldEq.symm
  let w:=f^[p-k.val] z
  have hRet:=GeneralMultibrot.ActualLittlePhaseHomeomorph.actual_return_image_little_fill hd O.L O.component O.connected O.bounded O.zero
  have hwK:w∈f ''littleFill O.L:=by
    obtain ⟨u,hu,he⟩:=(F.material k ▸ hz : z∈f^[k.val+1] ''littleFill O.L)
    change f^[p-k.val] z∈f ''littleFill O.L
    rw [←he,←iterate_add_apply,show p-k.val+(k.val+1)=1+p by have:=k.isLt;omega,iterate_add_apply]
    exact mem_image_of_mem _ (hRet ▸ mem_image_of_mem (f^[p]) hu)
  have hwFix:f^[r] w=w:=by
    dsimp [w]
    rw [←iterate_add_apply,Nat.add_comm,iterate_add_apply,hShort]
  have hwEq:w=F.oldy:=(actual_level_earlier_fixed_unique hc L hr hrp hwK hwFix).trans hOldEq.symm
  have hRootFix:f^[p] (f^[k.val] F.oldy)=f^[k.val] F.oldy:=by
    rw [←iterate_add_apply,Nat.add_comm,iterate_add_apply,hOldFix]
  have hz' :PeriodicPointOfPeriod d c z (r*p):=by
    refine ⟨Nat.mul_pos hr L.pos,?_⟩
    change f^[r*p] z=z
    rw [iterate_mul]
    exact Function.iterate_fixed hShort p
  have hy':PeriodicPointOfPeriod d c (f^[k.val] F.oldy) (r*p):=by
    refine ⟨Nat.mul_pos hr L.pos,?_⟩
    change f^[r*p] (f^[k.val] F.oldy)=f^[k.val] F.oldy
    rw [Nat.mul_comm,iterate_mul]
    exact Function.iterate_fixed hRootFix r
  have hForward:f^[p-k.val] z=f^[p-k.val] (f^[k.val] F.oldy):=by
    rw [←iterate_add_apply,show p-k.val+k.val=p by have:=k.isLt;omega,hOldFix]
    exact hwEq
  exact (periodic_iterate_injective hz' hy' (show orbitPoint d c z (p-k.val)=orbitPoint d c (f^[k.val] F.oldy) (p-k.val) from hForward)).trans (F.βphysical k).symm

end GeneralMultibrot.ActualDLRealAttachment
