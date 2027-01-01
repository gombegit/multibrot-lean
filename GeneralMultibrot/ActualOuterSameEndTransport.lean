/- Two genuine annular covers of the SAME physical end, where the
source domain contains an entire low collar of the target, transport
with exactly one turn. The inverse is only needed on a true small
substrip, so no false global univalence or boundary landing premise. -/
module
public import GeneralMultibrot.ActualPeriodicLowStripLift
public import GeneralMultibrot.ActualLocalInnerEndTransport
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.ActualLowEndPositiveDeck
open GeneralMultibrot.ActualLocalInnerEndTransport GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2300000

theorem actual_same_physical_end_one_turn {X Y:Set ℂ}{N:Filter ℂ}
    {R P:ℂ→ℂ}{h k:ℝ}(A:AF X N R h)(B:AF Y N P k)
    (hXY:X⊆Y)
    (hAonto:∀t>0,∃O∈N,O∩X⊆R '' S (min t h))
    (hBonto:∀t>0,∃O∈N,O∩Y⊆P '' S (min t k))
    (hNear:∃O∈N,O∩Y⊆X):
    ∃T:ℂ→ℂ,DifferentiableOn ℂ T (S h)∧MapsTo T (S h) (S k)∧
      (∀z∈S h,P (T z)=R z)∧(∀z∈S h,T (z+1)=T z+1):=by
  obtain ⟨T,e,hTd,hTm,hTe,hTp,hTlow⟩:=actual_periodic_low_strip_lift A.h_pos B hBonto
    A.diff (fun z hz=>hXY (A.maps hz)) A.period A.low
  have he:0<e:=actual_horizontal_lower_positive_deck A.h_pos hTd hTm hTp hTlow
  obtain ⟨O,hO,hOX⟩:=hNear
  obtain ⟨ε,hε,hBε⟩:=B.low O hO
  let r:=min ε k/2
  have hr:0<r:=half_pos (lt_min hε B.h_pos)
  have hrk:r<k:=(half_lt_self (lt_min hε B.h_pos)).trans_le (min_le_right _ _)
  have hrε:r<ε:=(half_lt_self (lt_min hε B.h_pos)).trans_le (min_le_left _ _)
  have hSub:S r⊆S k:=S_mono hrk.le
  have hBX:MapsTo P (S r) X:=fun z hz=>hOX ⟨hBε z (hSub hz) (hz.2.trans hrε), B.maps (hSub hz)⟩
  obtain ⟨V,e',hVd,hVm,hVe,hVp,hVlow⟩:=actual_periodic_low_strip_lift hr A hAonto
    (B.diff.mono hSub) hBX (fun z hz=>B.period z (hSub hz))
    (fun W hW=>by obtain ⟨δ,hδ,H⟩:=B.low W hW;exact ⟨δ,hδ,fun z hz hzi=>H z (hSub hz) hzi⟩)
  have he':0<e':=actual_horizontal_lower_positive_deck hr hVd hVm hVp hVlow
  let U:=T∘V
  have hUd:DifferentiableOn ℂ U (S r):=hTd.comp hVd hVm
  have hUm:MapsTo U (S r) (S k):=hTm.comp hVm
  have hUe:∀z∈S r,P (U z)=P z:=fun z hz=>(hTe _ (hVm hz)).trans (hVe _ hz)
  obtain ⟨η,hη,hBI⟩:=B.inj
  obtain ⟨δ,hδ,hTδ⟩:=hTlow η hη
  obtain ⟨τ,hτ,hVτ⟩:=hVlow δ hδ
  let t:=min r (min η τ)/2
  have ht:0<t:=half_pos (lt_min hr (lt_min hη hτ))
  let z:ℂ:=(t:ℝ)*I
  have hz:z∈S r:=by
    change 0<z.im∧z.im<r
    simp[z,mul_im,ht]
    dsimp[t];linarith [min_le_left r (min η τ)]
  have hzη:z.im<η:=by
    simp[z,mul_im];dsimp[t]
    have h: min r (min η τ)≤η:=(min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hzτ:z.im<τ:=by
    simp[z,mul_im];dsimp[t]
    have h: min r (min η τ)≤τ:=(min_le_right _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨n,hn⟩:=hBI z (hSub hz) (U z) (hUm hz) hzη (hTδ _ (hVm hz) (hVτ _ hz hzτ)) (hUe _ hz).symm
  have hEq:∀w∈S r,U w=w+n:=B.uniq (convex_S r).isPreconnected hUd.continuousOn
    (continuousOn_id.add continuousOn_const) hUm
    (fun w hw=>by rw[hUe _ hw,B.per (hSub hw) n]) hz hn
  have hTpI:=actual_peripheral_lift_int_shift hTp
  have heq:U (z+1)=U z+(e':ℂ)*(e:ℂ):=by
    change T (V (z+1))=T (V z)+_
    rw[hVp _ hz,hTpI _ (hVm hz)]
  have hz1:z+1∈S r:=by simpa only[Int.cast_one] using add_mem hz (1:ℤ)
  rw[hEq _ hz1,hEq _ hz] at heq
  have hProd:(e':ℂ)*(e:ℂ)=1:=by linear_combination -heq
  have hProdI:e'*e=1:=by exact_mod_cast hProd
  have he1:e=1:=by
    have H:=mul_le_mul_of_nonneg_right (show 1≤e' by omega) he.le
    rw[one_mul,hProdI] at H
    omega
  exact ⟨T,hTd,hTm,hTe,fun z hz=>by simpa[he1] using hTp z hz⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
