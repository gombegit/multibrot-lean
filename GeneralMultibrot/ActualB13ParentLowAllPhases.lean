/- SOURCE ONLY. Every absolute phase is handled by the literal
short inverse factor of the same arbitrary-cycle J. The target
lower path is the raw initial path when r=1, not the returned
beta path; otherwise it is the exact reverse member r−1. -/
module
public import GeneralMultibrot.ActualB13SuccessorPhasePetalCollar
public import GeneralMultibrot.ActualB13RetainedPinSquareKept
public import GeneralMultibrot.ActualB13RetainedB10ActualTuple
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5500000
local notation "𝔻" => ball (0:ℂ) 1

theorem actual_B13_parent_low_all_phases
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C Hlink C' Cx:ℝ}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    {n:ℕ}{ϑ Emax:ℝ}(R:RetainedActualB10PinTuple X n ϑ Emax)
    (i:Fin (T.p n))(j:Fin (T.q n)){J Sshort:ℂ→ℂ}
    (hSd:DifferentiableOn ℂ Sshort 𝔻)(hSm:MapsTo Sshort 𝔻 𝔻)(hS0:Sshort 0=0)
    (hJS:J=Sshort∘(((V.full n (b13PinZero T n)).data.Dyn.G)^[T.q n-j.val-1]))
    (hS:∀z∈𝔻,(criticalIter d c)^[T.p n-i.val] ((V.W n i).Φ (Sshort z))=(V.W n (b13PinZero T n)).Φ z)
    (hForward:∀z∈𝔻,(V.W n i).Φ (J z)=(criticalIter d c)^[i.val]
      ((V.W n (b13PinZero T n)).Φ ((((V.full n (b13PinZero T n)).data.Dyn.G)^[T.q n-j.val]) z))):
    ∀ε>0,∀ᶠ t in 𝓝[>] (0:ℝ),
      (((V.W n i).g j).T (J (R.D (R.returned (R.β,t))))).im<ε:=by
  let i₀:=b13PinZero T n
  let A:=V.W n i₀
  let N:=V.W n i
  let DynG:=(V.full n i₀).data.Dyn.G
  let r:=T.q n-j.val
  let s:=r-1
  let j':=childSuccessor (T.qBound n).1 j
  let L:=A.g j'
  let y:=(T.cell (n+2)).y
  let f:=criticalIter d c
  let x:=f^[(T.child n i j).val] y
  let zret:=fun t:ℝ=>R.returned (R.β,t)
  let zraw:=fun t:ℝ=>R.raw (R.β,t)
  let ν:=fun t:ℝ=>(DynG^[s]) (zraw t)
  let γ:=L.T∘ν
  have hr:r≤T.q n:=Nat.sub_le _ _
  have hrpos:0<r:=Nat.sub_pos_of_lt j.isLt
  have hs:s< T.q n:=by dsimp[s];omega
  have hsr:s+1=r:=by dsimp[s];omega
  have hidxr:b13PinIndex T n r=j:=b13_pin_reverse_exact T n j
  have hidxs:b13PinIndex T n s=j':=by
    have h:=reverseChildIndex_step (T.qBound n).1 hs
    change childSuccessor (T.qBound n).1 (b13PinIndex T n (s+1))=b13PinIndex T n s at h
    rw[hsr,hidxr] at h
    exact h.symm
  have ht:∀ᶠ t:ℝ in 𝓝[>]0,t∈Ioo 0 1:=Ioo_mem_nhdsGT one_pos
  have hret:∀ᶠ t in 𝓝[>] (0:ℝ),zret t∈𝔻:=ht.mono fun t h=>R.returnedMap ⟨R.betaI,h⟩
  have hRaw:∀ᶠ t in 𝓝[>] (0:ℝ),R.D (zret t)=zraw t:=ht.mono fun t h=>R.Dfirst t h
  have hRawM:∀ᶠ t in 𝓝[>] (0:ℝ),zraw t∈𝔻:=by
    filter_upwards[hret,hRaw] with t ht hEq
    rw[←hEq];exact R.Dmaps ht
  have hIm:MapsTo DynG 𝔻 𝔻:=(V.full n i₀).data.Dyn.Gmaps
  have hν:∀ᶠ t in 𝓝[>] (0:ℝ),ν t∈𝔻:=hRawM.mono fun t ht=>(hIm.iterate s) ht
  have hγ:∀ᶠ t in 𝓝[>] (0:ℝ),γ t∈S (A.childH j'):=hν.mono fun t ht=>L.maps ht
  have hγLow:∀ε>0,∀ᶠ t in 𝓝[>] (0:ℝ),(γ t).im<ε:=by
    intro ε hε
    by_cases hs0:s=0
    · have hidx0:b13PinIndex T n 0=j':=by rwa[hs0] at hidxs
      have H:=R.rawLow.eventually (Iio_mem_nhds hε)
      apply H.mono
      intro t ht
      change (L.T ((DynG^[s]) (zraw t))).im<ε
      rw[hs0,iterate_zero,id_eq]
      change (((V.W n (b13PinZero T n)).g (b13PinIndex T n 0)).T (R.raw (R.β,t))).im<ε at ht
      rw[hidx0] at ht
      exact ht
    · filter_upwards[ht,R.gammaLow s hs.le ε hε] with t ht' hlt
      have h:=R.lift s hs.le hs0 t ht'
      have hSγ:=R.gammaMem s hs.le t ht'
      rw[hidxs] at h hSγ
      change (L.T ((DynG^[s]) (zraw t))).im<ε
      rw[←h,L.right _ hSγ]
      exact hlt
  have hEqual:∀ᶠ t in 𝓝[>] (0:ℝ),J (R.D (zret t))=Sshort (L.T' (γ t)):=by
    filter_upwards[hRaw,hν] with t hraw hnu
    change J (R.D (zret t))=Sshort (L.T' (L.T (ν t)))
    rw[L.left _ hnu,hJS,hraw]
    rfl
  let θ:=if r=0 then R.β else (d:ℝ)^(T.p n*(T.q n-r))*R.α
  let σ:=fun t:ℝ=>if r=0 then t else (d:ℝ)^(T.p n*(T.q n-r))*(t/(d:ℝ)^(T.p n*T.q n))
  have hRay:∀ᶠ t in 𝓝[>] (0:ℝ),A.Φ ((DynG^[r]) (zraw t))=physicalStrip hd c (σ t,θ):=by
    filter_upwards[ht] with t ht'
    rw[←R.lift r hr hrpos.ne' t ht']
    exact R.ray r hr t ht'
  have hAngle:θ∈landingAngles d hd c (f^[j.val*T.p n] y):=by
    have hA:=R.angle r hr
    rw[hidxr] at hA
    simpa only[show (T.child n (b13PinZero T n) j).val=j.val*T.p n from Nat.add_zero _] using hA
  have hσ:Tendsto σ (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=R.sigma r hr
  have hLand:Tendsto (fun t=>N.Φ (J (R.D (zret t)))) (𝓝[>] (0:ℝ)) (𝓝 x):=
    actual_B13_retained_parent_low_from_round hd (T.qBound n).1 hForward hret R.Dmaps hRaw hRay hAngle hσ
  have hLand':Tendsto (fun t=>N.Φ (Sshort (L.T' (γ t)))) (𝓝[>] (0:ℝ)) (𝓝 x):=by
    apply hLand.congr'
    filter_upwards[hEqual] with t hEq
    exact congrArg N.Φ hEq
  have hx:x∈phaseChild T n i j:=
    (actual_state_next_flowers hd (T.qBound (n+1)).1 hc (T.yPeriod (n+1))
      (show (0:ℝ)<1 by norm_num) (T.L (n+1)) (T.L (n+2)) (T.G (n+1)) (T.G (n+2))
      (T.cell (n+1)) (T.cell (n+2)) (T.nest (n+1)) (T.child n i j)).2.2.1
  intro ε hε
  have hLow:=actual_B13_short_inverse_selected_low V n i j hSd hSm hS0 hS hγ hγLow hx hLand' ε hε
  filter_upwards[hEqual,hLow] with t he ht'
  rwa[he]

end GeneralMultibrot.ActualNormalizedFilledEnd
