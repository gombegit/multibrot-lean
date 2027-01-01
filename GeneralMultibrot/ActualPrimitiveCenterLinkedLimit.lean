/- The literal linked class is closed at an exact physical center
when approaching marked source disks share any fixed positive
physical ball about 0. No uniform radius over different copies is
required. The moved critical endpoint path is the actual straight
segment for a center, and the path homotopy lies in the marked
configuration space. -/
module
public import GeneralMultibrot.ActualPrimitiveLinkedOpenContinuation
public import GeneralMultibrot.Parameters
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveLinkedOpenContinuation
namespace GeneralMultibrot.ActualPrimitiveCenterLinkedLimit
set_option maxHeartbeats 3000000

theorem actual_center_config {d p:ℕ}{c:ℂ}(hc:IsCenter d c p):Config d p c:=by
  have hInj:Set.InjOn (fun k:ℕ=>(criticalIter d c)^[k] 0)
      (Iio (Function.minimalPeriod (criticalIter d c) 0)):=
    Function.iterate_injOn_Iio_minimalPeriod
  rw[hc.2] at hInj
  have hDistinct(i j:Fin p)(hne:i≠j):criticalOrbit d c i.val≠criticalOrbit d c j.val:=by
    intro he
    exact hne (Fin.ext (hInj i.isLt j.isLt he))
  refine ⟨hDistinct,?_⟩
  intro i hi h
  have hZ:criticalOrbit d c p=0:=hc.periodic.2
  have h0p:(0:ℕ)<p:=hc.1
  have he:criticalOrbit d c i.val=criticalOrbit d c 0:=by rw[←h,hZ,criticalOrbit_zero]
  have :i.val=0:=hInj i.isLt h0p he
  omega

theorem actual_center_const_marked {d p:ℕ}{c:ℂ}(hc:IsCenter d c p):
    (c,ContinuousMap.const unitInterval (0:ℂ))∈MarkedPaths d p:=by
  have hCfg:=actual_center_config hc
  refine ⟨hCfg,rfl,?_,?_⟩
  · exact hc.periodic.2.symm
  · intro t i hi he
    have hZ:criticalOrbit d c p=0:=hc.periodic.2
    exact hCfg.2 i hi (hZ.trans he)

theorem actual_linked_limit_at_center
    {ι:Type*}{l:Filter ι}[NeBot l]{d p:ℕ}{a c₀:ℂ}(hc:IsCenter d c₀ p)
    {c:ι→ℂ}(hLim:Tendsto c l (𝓝 c₀))
    {V:ι→Set ℂ}(hDisk:∀ᶠ j in l,Nonempty (ℂ≃ₜ↥(V j)))
    (hAvoid:∀ᶠ j in l,∀i:Fin p,Nat.lt 0 i.val→criticalOrbit d (c j) i.val∉V j)
    (hLinked:∀ᶠ j in l,Linked d p (c j) (V j) a)
    {r:ℝ}(hr:0<r)(hRoom:∀ᶠ j in l,ball (0:ℂ) r⊆V j):
    ∀Q:Set ℂ,(0:ℂ)∈Q→Linked d p c₀ Q a:=by
  let γ:=ContinuousMap.const unitInterval (0:ℂ)
  have hγ:(c₀,γ)∈MarkedPaths d p:=actual_center_const_marked hc
  obtain ⟨δ,hδ,hMark⟩:=moved_marked_near hγ
  have hNear:∀ᶠ j in l,c j∈ball c₀ δ:=hLim.eventually_mem (ball_mem_nhds _ hδ)
  have hCenterZero : criticalOrbit d c₀ p = 0 := hc.periodic.2
  have hEnd:Tendsto (fun j=>criticalOrbit d (c j) p) l (𝓝 0):=by
    rw [←hCenterZero]
    exact ((continuous_criticalOrbit d p).tendsto c₀).comp hLim
  have hSmall:∀ᶠ j in l,‖criticalOrbit d (c j) p‖<r:=by
    simpa only[mem_ball,dist_zero_right] using hEnd.eventually_mem (ball_mem_nhds (0:ℂ) hr)
  obtain ⟨j,hjD,hjA,hjL,hjR,hjN,hjS⟩:=(hDisk.and (hAvoid.and (hLinked.and (hRoom.and (hNear.and hSmall))))).exists
  obtain ⟨E⟩:=hjD
  obtain ⟨η,hη,hPath⟩:=hjL
  let η':C(unitInterval,ℂ):=(moved d p c₀ γ).curry (c j)
  have hη'M:(c j,η')∈MarkedPaths d p:=hMark _ hjN
  have hη'V:range η'⊆V j:=by
    rintro _ ⟨t,rfl⟩
    apply hjR
    rw[mem_ball_zero_iff]
    change ‖γ t+(t:ℝ) • (criticalOrbit d (c j) p-criticalOrbit d c₀ p)‖<r
    rw[hCenterZero,sub_zero]
    simp only[γ,ContinuousMap.const_apply,zero_add,norm_smul,Real.norm_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans_lt hjS
  have hηM:(c j,η)∈MarkedPaths d p:=hPath.target_mem
  have hSame:=actual_disk_paths_joined E hjA hηM hη'M hη hη'V
  have hBack:= (moved_joined_on_ball hδ hMark hjN).symm
  have hFull:JoinedIn (MarkedPaths d p) (a,γ) (c₀,γ):=hPath.trans (hSame.trans hBack)
  intro Q hQ
  refine ⟨γ,?_,hFull⟩
  rintro _ ⟨t,rfl⟩
  exact hQ
end GeneralMultibrot.ActualPrimitiveCenterLinkedLimit
