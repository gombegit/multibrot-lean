/-
The normalized beta-chain compact inverse petals now lift back to
EVERY positive old physical residue. The model zero phase occurs
at relative index q−1, not 0, under the positive phase chart.
All larger preimage times are the actual global p*s polynomial
iterate, and each selected petal is an entire inverse component.
-/
module
public import GeneralMultibrot.ActualDLPhysicalFullModelComponent
public import GeneralMultibrot.ActualDLAllInversePetals
public import GeneralMultibrot.ActualAllResidueParentChart
public import GeneralMultibrot.ActualRelativeChildChartImages
public import GeneralMultibrot.ActualGRLocalReturnShrink
public import GeneralMultibrot.ActualLittleFillProperties
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualDLPhysicalFullModelComponent GeneralMultibrot.ActualDLAllInversePetals
open GeneralMultibrot.ActualAllResidueParentChart GeneralMultibrot.ActualRelativeChildChartImages
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPreimageFullness GeneralMultibrot.ActualFineIslandComponentChain
namespace GeneralMultibrot.ActualDLPhysicalFatComponents
set_option maxHeartbeats 2000000

theorem actual_return_cycle_image {d p:ℕ}{c:ℂ}(L:LittleReturn d c p)
    (hRet:(criticalIter d c)^[p] ''littleFill L=littleFill L)(r:ℕ):
    (criticalIter d c)^[p*r] ''littleFill L=littleFill L:=by
  let f:=criticalIter d c
  let F:=f^[p]
  rw[iterate_mul]
  change F^[r] ''littleFill L=littleFill L
  induction r with
  | zero=>simp only[iterate_zero,image_id]
  | succ r ih=>rw[iterate_succ',image_comp,ih];exact hRet

/-- All arbitrary positive phase images of an actual full return
are again compact full and connected, by exact residue reduction
and the whole component geometry. -/
theorem actual_arbitrary_phase_compact_full {d p:ℕ}(hd:2≤d)(hp:0<p){c:ℂ}
    (L:LittleReturn d c p)(hK:IsCompact (littleFill L))(hKc:IsPreconnected (littleFill L))
    (hKf:IsPreconnected (littleFill L)ᶜ)(hK0:(0:ℂ)∈littleFill L)
    (hRet:(criticalIter d c)^[p] ''littleFill L=littleFill L)(j:ℕ):
    IsCompact ((criticalIter d c)^[j] ''littleFill L)∧
    IsConnected ((criticalIter d c)^[j] ''littleFill L)∧
    IsPreconnected ((criticalIter d c)^[j] ''littleFill L)ᶜ:=by
  let f:=criticalIter d c
  let K:=littleFill L
  let i:=j%p
  have hEq:f^[j] ''K=f^[i] ''K:=by
    calc
      f^[j] ''K=f^[i+p*(j/p)] ''K:=by rw[show i+p*(j/p)=j from Nat.mod_add_div _ _]
      _=f^[i] ''K:=by rw[iterate_add,image_comp,actual_return_cycle_image L hRet]
  rw[hEq]
  let z:=f^[i] 0
  have hz:z∈f^[i] ''K:=mem_image_of_mem _ hK0
  have hi:i<p:=Nat.mod_lt _ hp
  have hComp:=actual_periodic_little_phase_iterated_component hd hp L hKc hRet (p-i) i z hz
  have he:i+(p-i)=p:=Nat.add_sub_of_le hi.le
  rw[he,hRet] at hComp
  have hPre:f^[p-i] z∈K:=(show z∈(f^[p-i])⁻¹'K from connectedComponentIn_subset _ _ (hComp ▸ hz))
  rw[hComp]
  exact actual_inverse_component_compact_full hd c hK hKf hPre

/-- Complete normalized backward chain to physical old residue.
A true q-model zero petal corresponds to absolute index
(q−1)*p+i+1. The next j relative iterates preserve that offset. -/
theorem actual_physical_fat_components {d p q:ℕ}(hd:2≤d)(hp:0<p)(hq:0<q)
    {c a:ℂ}(P:MarkedReturnData d p c)(C:MarkedReturnData d (p*q) c)
    (hSub:littleFill C.L⊆littleFill P.L)
    (L:LittleReturn d a q)
    (hLU:L.U=connectedComponentIn (((criticalIter d a)^[q])⁻¹' L.V) 0)
    (hLVc:IsPreconnected L.V)(hLVb:Bornology.IsBounded L.V)(hL0:(0:ℂ)∈littleFill L)
    (J:ℂ≃ₜℂ)(hConj:∀z∈P.L.U,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))
    (hImg:J ''littleFill P.L=filledJuliaSet d a)(hChildImg:J ''littleFill C.L=littleFill L)
    (R:ℕ→Set ℂ)(hRG:∀t,R t⊆filledJuliaSet d a)(hRn:∀t,(R t).Nontrivial)
    (hRcomp:∀t s,t≤s→∀z∈R t,R t=connectedComponentIn (((criticalIter d a)^[s])⁻¹'((criticalIter d a)^[s-t] ''littleFill L)) z)
    (i:Fin p):
    let K:=(criticalIter d c)^[i.val+1] ''littleFill P.L
    let T:=J∘((criticalIter d c)^[p-i.val-1])
    let Q:ℕ→Set ℂ:=fun j=>(criticalIter d c)^[(q-1+j)*p+i.val+1] ''littleFill C.L
    let Z:ℕ→Set ℂ:=fun t=>K∩T⁻¹'R t
    (∀t,T ''Z t=R t∧IsCompact (Z t)∧IsConnected (Z t)∧IsPreconnected (Z t)ᶜ∧(Z t).Nontrivial)∧
    (∀t s,t≤s→∀z∈Z t,Z t=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'Q (s-t)) z)∧
    (∀j,T ''Q j=(criticalIter d a)^[j] ''littleFill L)∧
    ContinuousOn T K∧InjOn T K∧T ''K=filledJuliaSet d a∧
    MapsTo ((criticalIter d c)^[p]) K K∧∀z∈K,T ((criticalIter d c)^[p] z)=criticalIter d a (T z):=by
  let f:=criticalIter d c
  let g:=criticalIter d a
  let F:=f^[p]
  let K0:=littleFill P.L
  let C0:=littleFill C.L
  let K:=f^[i.val+1] ''K0
  let T:=J∘f^[p-i.val-1]
  let Q:ℕ→Set ℂ:=fun j=>f^[(q-1+j)*p+i.val+1] ''C0
  let Z:ℕ→Set ℂ:=fun t=>K∩T⁻¹'R t
  obtain ⟨V,V',hTail,hKC,hKG,hVo,hV'o,hKV,hV'V,hTc,hTi,hTo,hTimg,hTconj,_⟩:=
    actual_parent_chart_every_residue hd hp i.isLt P.L P.component P.connected P.bounded P.full P.skip P.zero
      J.continuous.continuousOn J.injective.injOn (fun W hW _=>J.isOpenMap W hW) P.L.Uopen
      (littleFill_subset_U P.L) (subset_refl _) hConj hImg
  obtain ⟨hK0c,hK0p,hK0f,_⟩:=actual_little_fill_geometry hd hp P.L P.component P.bounded P.full P.skip P.zero
  obtain ⟨hC0c,hC0p,hC0f,_⟩:=actual_little_fill_geometry hd (Nat.mul_pos hp hq) C.L C.component C.bounded C.full C.skip C.zero
  have hRet:=actual_return_image_little_fill hd P.L P.component P.connected P.bounded P.zero
  have hCRet:=actual_return_image_little_fill hd C.L C.component C.connected C.bounded C.zero
  have hLRet:=actual_return_image_little_fill hd L hLU hLVc hLVb hL0
  have hQK:∀j,Q j⊆K:=by
    intro j
    rintro z ⟨w,hw,rfl⟩
    have hF:(F^[q-1+j]) w∈K0:=(show MapsTo F K0 K0 from fun z hz=>littleFill_return_invariant P.L hz).iterate _ (hSub hw)
    refine ⟨_,hF,?_⟩
    change f^[i.val+1] (F^[q-1+j] w)=f^[(q-1+j)*p+i.val+1] w
    rw[←iterate_mul,←iterate_add_apply,show i.val+1+p*(q-1+j)=(q-1+j)*p+i.val+1 by ring]
  have hQG(j:ℕ):IsCompact (Q j)∧IsConnected (Q j)∧IsPreconnected (Q j)ᶜ:=
    actual_arbitrary_phase_compact_full hd (Nat.mul_pos hp hq) C.L hC0c hC0p hC0f C.zero hCRet _
  have hQImg(j:ℕ):T ''Q j=g^[j] ''littleFill L:=by
    have h:=actual_relative_child_model_image i.isLt P.L C.L L (littleFill_subset_U P.L) hConj hSub hChildImg (q-1+j)
    change T ''Q j=g^[q-1+j+1] ''littleFill L at h
    have he:g^[q-1+j+1] ''littleFill L=g^[j] ''littleFill L:=by
      rw[show q-1+j+1=j+q by omega,iterate_add,image_comp,hLRet]
    exact h.trans he
  have hKCyc(s:ℕ):f^[i.val+1+p*s] ''K0=K:=by
    rw[iterate_add,image_comp,actual_return_cycle_image P.L hRet]
  have hOld:∀s:ℕ,∀z∈K,K=connectedComponentIn ((f^[p*s])⁻¹'K) z:=by
    intro s z hz
    have h:=actual_periodic_little_phase_iterated_component hd hp P.L hK0p hRet (p*s) (i.val+1) z hz
    rwa[hKCyc] at h
  have hKInv:MapsTo F K K:=by
    rintro z ⟨w,hw,rfl⟩
    change f^[p] (f^[i.val+1] w)∈K
    rw[←iterate_add_apply,Nat.add_comm p,iterate_add_apply]
    exact mem_image_of_mem _ (littleFill_return_invariant P.L hw)
  have hTcom:∀z∈K,T (F z)=g (T z):=fun z hz=>hTconj z (hKV hz)
  have hRc:∀t s,t≤s→∀z∈R t,R t=connectedComponentIn ((g^[s])⁻¹'(T ''Q (s-t))) z:=by
    intro t s hs z hz
    rw[hQImg];exact hRcomp t s hs z hz
  obtain ⟨hGeo,hComp⟩:=actual_full_model_chain_pullback hd hKC (hTc.mono (hKV.trans hV'V))
    (hTi.mono (hKV.trans hV'V)) hTimg hKInv hTcom hOld R Q hQK
      (fun j=>(hQG j).1) (fun j=>(hQG j).2.2) hRG hRn hRc
  exact ⟨hGeo,hComp,hQImg,hTc.mono (hKV.trans hV'V),hTi.mono (hKV.trans hV'V),hTimg,hKInv,hTcom⟩

end GeneralMultibrot.ActualDLPhysicalFatComponents
