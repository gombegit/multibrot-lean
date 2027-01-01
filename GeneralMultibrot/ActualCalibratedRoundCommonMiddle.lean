/- Closing the true selected child-side round: at the repeated
zeroth child use its SAME physical ring, same nested link and its
actual calibrated two accesses. Both closing paths are the literal
endpoints of the ONE full returned band. -/
module
public import GeneralMultibrot.ActualCalibratedRoundAssembly
public import GeneralMultibrot.ActualSelectedChildAxisReindex
public import GeneralMultibrot.ActualFullBandEndpointPathTransfer
public import GeneralMultibrot.ActualMarkedLowFilterLimit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4000000

theorem actual_calibrated_round_common_middle {d bound:ℕ}{m H C Cmove δ:ℝ}
    (hd:2≤d)(hm:0<m)(hH:0<H)(hC:0≤C)(hMove:0≤Cmove)(hδ:0<δ):
    ∃E:ℝ,0≤E∧∀{q r:ℕ}(hq:2≤q)(hqb:q≤bound)(hr:0<r)
      {c:ℂ}(hc:c∈multibrotSet d){a:Fin q→ℂ}{Y:Set ℂ}{K:Fin q→Set ℂ}{T:Fin q→Fin r→Set ℂ}
      {C₀ mOuter HOuter:ℝ}
      (M:∀j:Fin q,ActualNextOuterAxisData hd c (a j) Y (K j) (T j) δ C₀ mOuter HOuter)
      (ha:∀j,a j∈K j)(haJ:∀j,a j∈filledJuliaSet d c)(hT:∀j u,T j u⊆K j)
      {h:Fin q→ℝ}{R:Fin q→ℂ→ℂ}
      (J:∀j:Fin q,ActualNextAxisLink (M j) (h j) H C (R j))
      (P:ActualParentMarkedRoundCore d q m H C Cmove)
      (hPH:∀i,P.h i=h (reverseChildIndex hq i))
      (hPR:∀i≤q,∀z∈S (P.h i),P.R (P.A i z)=R (reverseChildIndex hq i) z)
      (θ:ℕ→ℝ)
      (Achild:∀i:ℕ,∀hi:i≤q,ActualSelectedChildAxisData (M (reverseChildIndex hq i))
        (J (reverseChildIndex hq i)) (θ i) (P.γ i))
      (G':ℕ→ℂ→ℂ)
      (hG':∀i<q,DifferentiableOn ℂ (G' i) (ball 0 1)∧MapsTo (G' i) (ball 0 1) (ball 0 1)∧G' i 0=0)
      (hCross:∀i<q,∀u∈ball (0:ℂ) 1,
        P.F (((M (reverseChildIndex hq (i+1))).B.Q∘(M (reverseChildIndex hq (i+1))).D.φ∘
          (M (reverseChildIndex hq (i+1))).p) (G' i u))=
        ((M (reverseChildIndex hq i)).B.Q∘(M (reverseChildIndex hq i)).D.φ∘(M (reverseChildIndex hq i)).p) u)
      {p P₀:ℂ→ℂ}(L:ActualLiftedEnd p P₀ (h (reverseChildIndex hq 0)))
      (hA0:∀z∈S (P.h 0),P.A 0 z=L.T' z)
      (hLow:∀i≤q,∀ε>0,∀ᶠ t in 𝓝[>] (0:ℝ),(P.γ i t).im<ε)
      {D α β A B:ℝ}{k:ℤ}(hD:0<D)(hβ:β=D*α-k)(hSpan:B<A+1)
      (hαI:α∈Icc A B)(hβI:β∈Icc A B)
      {zret zraw:ℝ×ℝ→ℂ}{I:ℂ→ℂ}
      (hUc:ContinuousOn zret (Icc A B×ˢIoo 0 1))
      (hUm:MapsTo zret (Icc A B×ˢIoo 0 1) (ball 0 1))
      (hUphys:∀z∈Icc A B×ˢIoo (0:ℝ) 1,P.R (zret z)=physicalStrip hd c (z.2,z.1))
      (hExact:∀z∈Icc A B×ˢIoo (0:ℝ) 1,(Nat.iterate I q) (zraw z)=zret ((z.1+k)/D,z.2/D))
      (hγ0:∀t∈Ioo (0:ℝ) 1,P.γ 0 t=L.T (zret (β,t)))
      (hγq:∀t∈Ioo (0:ℝ) 1,P.γ q t=L.T ((Nat.iterate I q) (zraw (β,t)))),
      ∀i:ℕ,∀hi:i≤q,∃z∈S (P.h i),z.im=P.h i/2∧dd 0 (P.A i z)≤E∧dd 0 ((Achild i hi).B z)≤E:=by
  obtain ⟨E,hE,hMiddle⟩:=actual_round_path_data_common_middle (bound:=bound) hd hm hH hC hMove hδ
  refine ⟨E,hE,?_⟩
  intro q r hq hqb hr c hc a Y K T C₀ mOuter HOuter M ha haJ hT h R J P hPH hPR θ Achild G' hG' hCross
    p P₀ L hA0 hLow D α β A B k hD hβ hSpan hαI hβI zret zraw I hUc hUm hUphys hExact hγ0 hγq i hi
  let j₀:=reverseChildIndex hq 0
  let M₀:=M j₀
  let J₀:=J j₀
  let C₀':=Achild 0 (Nat.zero_le q)
  let Cq:=actual_selected_child_axis_reindex M J (reverseChildIndex_last hq) (Achild q le_rfl)
  have hCq:Cq.B=(Achild q le_rfl).B:=actual_selected_child_axis_reindex_B M J _ _
  obtain ⟨W,hWh,hWA,hWR,hWB⟩:=actual_calibrated_round_assembly hd hq M J P hPH hPR θ Achild G' hG' hCross
  have hh0:W.h 0=h j₀:=by rw[hWh,hPH]
  let L':=actual_lifted_end_height_reindex hh0.symm L
  have hA0':∀z∈S (W.h 0),W.A 0 z=L'.T' z:=by
    intro z hz
    rw[hWA,actual_lifted_end_height_reindex_T']
    exact hA0 z (hWh ▸ hz)
  have hEq0:∀z∈S (h j₀),C₀'.B z=C₀'.l (J₀.ξ z):=C₀'.eq
  have hEqq:∀z∈S (h j₀),Cq.B z=Cq.l (J₀.ξ z):=Cq.eq
  have hγS0:∀ᶠ t in 𝓝[>] (0:ℝ),P.γ 0 t∈S (h j₀):=by
    rw[←hPH 0];exact P.hγ 0 (Nat.zero_le q)
  have hγSq:∀ᶠ t in 𝓝[>] (0:ℝ),P.γ q t∈S (h j₀):=by
    rw[←hPH 0,←P.hCyc];exact P.hγ q le_rfl
  have hEnd0:Tendsto (fun t=>C₀'.l (J₀.ξ (P.γ 0 t))) (𝓝[>] (0:ℝ)) (𝓝 0):=
    C₀'.low.congr' (hγS0.mono fun _ ht=>hEq0 _ ht)
  have hEndq:Tendsto (fun t=>Cq.l (J₀.ξ (P.γ q t))) (𝓝[>] (0:ℝ)) (𝓝 0):=
    Cq.low.congr' (hγSq.mono fun _ ht=>hEqq _ ht)
  have hlo0:=actual_marked_low_im_tendsto hγS0 (hLow 0 (Nat.zero_le q))
  have hloq:=actual_marked_low_im_tendsto hγSq (hLow q le_rfl)
  obtain ⟨hL0,hLq,hEnd0',hEndq'⟩:=actual_full_band_endpoint_path_transfer hD hβ hβI L hExact hγ0 hγq hlo0 hloq hEnd0 hEndq
  let Z:=fun u:Fin r=>M₀.D.ψ '' (M₀.B.H '' T j₀ u)
  have hZ:∀u,Z u⊆M₀.D.ψ '' M₀.B.C:=by
    intro u
    rw[←M₀.B.HC]
    exact image_mono (image_mono (hT j₀ u))
  let j:Fin r:=⟨0,hr⟩
  have hBig:δ≤Metric.diam (Z j):=M₀.hSize j
  have hp':GeneralMultibrot.UnboundedCuspTheory.Univ (physicalDomain (ball (0:ℂ) 1) Z) M₀.p:=
    ⟨M₀.hp.diff,M₀.hp.maps,M₀.hp.deriv_ne,M₀.hp.lift⟩
  have hPhys:∀z∈S (W.h 0),M₀.B.Q (M₀.D.φ (M₀.ring.P (J₀.ξ z)))=W.R (L'.T' z):=by
    intro z hz
    have H:=hPR 0 (Nat.zero_le q) z (hWh ▸ hz)
    rw[hWR,actual_lifted_end_height_reindex_T',←hA0 z (hWh ▸ hz),H]
    exact J₀.physical z (hh0 ▸ hz)
  have hB0:∀z∈S (W.h 0),W.B 0 z=C₀'.l (J₀.ξ z):=by
    intro z hz
    rw[hWB 0 (Nat.zero_le q)]
    exact hEq0 z (hh0 ▸ hz)
  have hBq:∀z∈S (W.h 0),W.B q z=Cq.l (J₀.ξ z):=by
    intro z hz
    rw[hWB q le_rfl,←hCq]
    exact hEqq z (hh0 ▸ hz)
  have Hmiddle:=hMiddle (by omega) hqb W hc M₀.B (ha j₀) (haJ j₀) M₀.D M₀.ring hZ hBig hp' M₀.hp0
    L' hA0' (hh0.symm ▸ J₀.diff) (hh0.symm ▸ J₀.maps) (hh0.symm ▸ J₀.period)
    (hh0.symm ▸ J₀.low) hPhys hSpan hβI hαI hUc hUm (by simpa[hWR] using hUphys)
    (by simpa[L'] using hL0) (by simpa[L'] using hLq) C₀'.L Cq.L hB0 hBq
    (by simpa[L'] using hEnd0') (by simpa[L'] using hEndq') i hi
  simpa only[hWh,hWA,hWB i hi] using Hmiddle

end GeneralMultibrot.ActualNormalizedFilledEnd
