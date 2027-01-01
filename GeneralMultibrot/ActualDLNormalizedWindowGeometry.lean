/- Entire normalized inverse bush carries the complete d^s marker
family and the true selected beta window. The before/after actual
fat petals occupy both sides and all the needed angular inequalities
follow from strict physical window widths. -/
module
public import GeneralMultibrot.ActualDLFatBaseOutsideSector
public import GeneralMultibrot.ActualDLFatThinEndpointGeometry
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLFullInverseMarkerSectors
open GeneralMultibrot.ActualDLFatThinEndpointGeometry GeneralMultibrot.ActualDLModelFatChain
open GeneralMultibrot.ActualDLFatBaseOutsideSector GeneralMultibrot.ActualDLBetaAngularWindow
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualDLActualTree
open GeneralMultibrot.ActualDLCompactInverseChain GeneralMultibrot.ActualDLFatRetention GeneralMultibrot.ActualFixedSectorComplements GeneralMultibrot.ActualDLAllInversePetals GeneralMultibrot.ActualDLTrueChainComponents
namespace GeneralMultibrot.ActualDLNormalizedWindowGeometry
set_option maxHeartbeats 1800000

/-- Actual normalized finite marker/window geometry from the already
constructed fat chain and full invariant child bush. It proves
all geometric side/count hypotheses of the true ordinary-order
window theorem in model coordinates. -/
theorem actual_normalized_window_marker_geometry {d s k M:ℕ}(hd:2≤d){c a:ℂ}
    (hc:c∈multibrotSet d)(hM:0<M)(hMD:2*M<d^s)(hk:0<k)(hks:k≤s)
    {E:Set ℂ}(hEG:E⊆filledJuliaSet d c)(hEM:MapsTo (criticalIter d c) E E)(hcE:c∈E)
    (Base:RaySector hd c)(hx:Base.x∈E)(hDis:Disjoint E Base.reg)
    (hA0:Base.A<0)(hB0:0<Base.B)(hReg:∀j:ℕ,(criticalIter d c)^[j] c≠Base.x)
    (ha:criticalIter d c a=a)(hxa:Base.x≠a)
    (R:ℕ→Set ℂ)(hR0:R 0⊆E)(hRn:∀t,(R t).Nontrivial)(hRG:∀t,R t⊆filledJuliaSet d c)
    (hStep:∀t,criticalIter d c ''R (t+1)=R t)
    (W:RaySector hd c)(hWa:(criticalIter d c)^[k] W.x=a)
    (hPrev:R (k-1)∩closure W.reg={W.x})(hNext:R k⊆closure W.reg)
    (hWideL:W.A*(d:ℝ)^s< -(M:ℝ)-1)(hWideR:(M:ℝ)<W.B*(d:ℝ)^s):
    let K:=((criticalIter d c)^[s])⁻¹'E
    ∃P:Fin (d^s)→RaySector hd c,
      Injective (fun i=>(P i).x)∧
      (∀i,(P i).A=(Base.A+i.val)/(d:ℝ)^s∧(P i).B=(Base.B+i.val)/(d:ℝ)^s∧
        (criticalIter d c)^[s] (P i).x=Base.x∧(P i).x∈K∧Disjoint K (P i).reg∧
        closure (P i).reg∩K={(P i).x}∧physicalStrip hd c (1,i.val/(d:ℝ)^s)∈(P i).reg∧
        BijOn ((criticalIter d c)^[s]) (P i).reg Base.reg)∧
      (∀i,(P i).x≠W.x)∧W.x∈K∧(K∩W.reg).Nonempty∧(K∩W.opp.reg).Nonempty∧
      StrictMono (fun i=>(P i).A)∧(∀i,(P i).A<(P ⟨0,by omega⟩).A+1)∧
      (P ⟨M,by omega⟩).A<W.B∧W.A+1<(P ⟨d^s-M,by omega⟩).A:=by
  let f:=criticalIter d c
  let K:=f^[s] ⁻¹'E
  let D:ℝ:=(d:ℝ)^s
  have hD:0<D:=by positivity
  have hDcast:((d^s:ℕ):ℝ)=D:=by norm_num[D]
  obtain ⟨P,hPI,hP⟩:=actual_complete_inverse_marker_sectors hd hc hEG hEM hcE Base hx hDis hA0 hB0 hReg s
  have hRSub(t:ℕ)(ht:t≤s):R t⊆K:=by
    intro z hz
    have hImg:=actual_chain_image_before (d:=d) (c:=c) (R:=R) hStep t t le_rfl
    have hz0:f^[t] z∈R 0:=by rw[Nat.sub_self] at hImg;exact hImg ▸ mem_image_of_mem _ hz
    change f^[s] z∈E
    rw[←Nat.sub_add_cancel ht,iterate_add_apply]
    exact (hEM.iterate _) (hR0 hz0)
  have hwP:W.x∈R (k-1):=(hPrev.symm ▸ mem_singleton _).1
  have hW:W.x∈K:=hRSub (k-1) (by omega) hwP
  have hwS:f^[s] W.x=a:=by
    rw[←Nat.sub_add_cancel hks,iterate_add_apply,hWa]
    exact Function.iterate_fixed ha _
  have hPW(i:Fin (d^s)):(P i).x≠W.x:=by
    intro he
    have h: f^[s] W.x=Base.x:=he ▸ (hP i).2.2.1
    exact hxa (h.symm.trans hwS)
  have hMatU:(K∩W.reg).Nonempty:=by
    obtain ⟨u,hu,v,hv,hne⟩:=hRn k
    have hh:∃z∈R k,z≠W.x:=by
      by_cases he:u=W.x
      · exact ⟨v,hv,fun h=>hne (he.trans h.symm)⟩
      · exact ⟨u,hu,he⟩
    obtain ⟨z,hz,hne⟩:=hh
    have hZ:z∈closure W.reg∩filledJuliaSet d c:=⟨hNext hz,hRG k hz⟩
    rw[W.closed_filled hc] at hZ
    exact ⟨z,hRSub k hks hz,(hZ.resolve_right (fun h=>hne (mem_singleton_iff.1 h))).1⟩
  have hMatV:(K∩W.opp.reg).Nonempty:=by
    obtain ⟨u,hu,v,hv,hne⟩:=hRn (k-1)
    have hh:∃z∈R (k-1),z≠W.x:=by
      by_cases he:u=W.x
      · exact ⟨v,hv,fun h=>hne (he.trans h.symm)⟩
      · exact ⟨u,hu,he⟩
    obtain ⟨z,hz,hne⟩:=hh
    have hzO:z∈(closure W.reg)ᶜ:=fun h=>hne (mem_singleton_iff.1 (hPrev ▸ (show z∈R (k-1)∩closure W.reg from ⟨hz,h⟩)))
    exact ⟨z,hRSub (k-1) (by omega) hz,(W.opp_eq hc).symm ▸ hzO⟩
  have hAO:StrictMono (fun i=>(P i).A):=by
    intro i j hij
    change (P i).A<(P j).A
    rw[(hP i).1,(hP j).1]
    have hh:(i.val:ℝ)<(j.val:ℝ):=by exact_mod_cast (show i.val<j.val from hij)
    exact (div_lt_div_iff_of_pos_right hD).2 (by linarith)
  have hA1(i:Fin (d^s)):(P i).A<(P ⟨0,by omega⟩).A+1:=by
    rw[(hP i).1,(hP ⟨0,by omega⟩).1]
    simp only[Fin.val_mk,Nat.cast_zero]
    change (Base.A+(i.val:ℝ))/D<(Base.A+0)/D+1
    have hi:(i.val:ℝ)<D:=by rw[←hDcast];exact_mod_cast i.isLt
    rw[show (Base.A+0)/D+1=(Base.A+D)/D by field_simp[hD.ne'];ring]
    exact (div_lt_div_iff_of_pos_right hD).2 (by linarith)
  have hRight:(P ⟨M,by omega⟩).A<W.B:=by
    rw[(hP ⟨M,by omega⟩).1]
    change (Base.A+(M:ℝ))/D<W.B
    apply (div_lt_iff₀ hD).2
    linarith
  have hLeft:W.A+1<(P ⟨d^s-M,by omega⟩).A:=by
    rw[(hP ⟨d^s-M,by omega⟩).1]
    change W.A+1<(Base.A+((d^s-M:ℕ):ℝ))/D
    apply (lt_div_iff₀ hD).2
    rw[Nat.cast_sub (by omega:M≤d^s),hDcast,add_mul,one_mul]
    linarith[Base.B1,hB0,hWideL]
  exact ⟨P,hPI,hP,hPW,hW,hMatU,hMatV,hAO,hA1,hRight,hLeft⟩

end GeneralMultibrot.ActualDLNormalizedWindowGeometry
