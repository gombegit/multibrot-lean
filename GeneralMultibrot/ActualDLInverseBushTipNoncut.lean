/- A genuine selected whole inverse bush of a finite connected
petal bouquet, with all true (possibly touching) inverse petals.
At a tip belonging to exactly one target petal and its
univalent selected inverse, the entire inverse bush is noncut.
This identifies the normalized zero-bin attachment ordinary
direction without a fake global unwrapped-angle division. -/
module
public import GeneralMultibrot.ActualDLSinglePetalNoncut
public import GeneralMultibrot.ActualDLThinInversePetalFamily
public import GeneralMultibrot.CanonicalActualFineIslandFamily
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualDLSinglePetalNoncut GeneralMultibrot.ActualPhaseAInnerNoCut
open GeneralMultibrot.ActualDLThinInversePetalFamily GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualSelectedDiskCapture GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
namespace GeneralMultibrot.ActualDLInverseBushTipNoncut
set_option maxHeartbeats 2100000

/-- Complete selected inverse petals of a whole connected inverse
bush, allowing original petals to touch. Finite regular marking
is NOT a hypothesis: one arbitrary physical point in each target
petal suffices for finite fibers and complete component cover. -/
theorem actual_overlapping_inverse_petals {d s:ℕ}(hd:2≤d){c:ℂ}
    {ι:Type}[Fintype ι](B:ι→Set ℂ)(b:ι→ℂ)(hb:∀i,b i∈B i)
    (hB:∀i,IsCompact (B i)∧IsConnected (B i)∧IsPreconnected (B i)ᶜ∧(B i).Nontrivial)
    {W:Set ℂ}{z₀:ℂ}(hz₀:z₀∈W)(hW:W=connectedComponentIn (((criticalIter d c)^[s])⁻¹'(⋃i,B i)) z₀):
    ∃κ:Type,∃hκ:Fintype κ,∃j:κ→ι,∃Q:κ→Set ℂ,
      (∀k,Q k⊆W∧IsCompact (Q k)∧IsConnected (Q k)∧IsPreconnected (Q k)ᶜ∧(Q k).Nontrivial∧
        ((criticalIter d c)^[s]) ''Q k=B (j k)∧
        ∀v∈Q k,Q k=connectedComponentIn (((criticalIter d c)^[s])⁻¹'B (j k)) v)∧W=⋃k,Q k:=by
  classical
  let F:=((criticalIter d c)^[s])
  let Z:ι→Set ℂ:=fun i=>{z|z∈W∧F z=b i}
  let κ:Type:=Σi:ι,Z i
  have hZf:∀i,(Z i).Finite:=fun i=>(actual_iterate_fiber_finite hd c (b i) s).subset (fun _ hz=>hz.2)
  letI hZi(i:ι):Fintype (Z i):=(hZf i).fintype
  let j:κ→ι:=fun k=>k.1
  let Q:κ→Set ℂ:=fun k=>connectedComponentIn (F⁻¹'B (j k)) k.2.val
  have hWz(v:ℂ)(hv:v∈W):W=connectedComponentIn (F⁻¹'(⋃i,B i)) v:=hW.trans (connectedComponentIn_eq (hW ▸ hv))
  have hQW(k:κ):Q k⊆W:=by
    rw[hWz _ k.2.2.1]
    exact connectedComponentIn_mono _ (preimage_mono (subset_iUnion B (j k)))
  have hQmap(k:κ):F k.2.val∈B (j k):=k.2.2.2.symm ▸ hb _
  have hQG(k:κ):IsCompact (Q k)∧IsConnected (Q k)∧IsPreconnected (Q k)ᶜ:=
    actual_inverse_component_compact_full hd c (hB _).1 (hB _).2.2.1 (hQmap k)
  have hQsurj(k:κ):F ''Q k=B (j k):=actual_iterate_full_component_surj hd c (hB _).1 (hB _).2.1
    (hB _).2.2.1 (hB _).2.2.2 s _ (hQmap k)
  refine ⟨κ,inferInstance,j,Q,fun k=>⟨hQW k,(hQG k).1,(hQG k).2.1,(hQG k).2.2,?_,hQsurj k,?_⟩,?_⟩
  · obtain ⟨u,hu,v,hv,hne⟩:=(hB (j k)).2.2.2
    obtain ⟨z,hz,he⟩:= (hQsurj k).symm ▸ hu
    obtain ⟨w,hw,hf⟩:= (hQsurj k).symm ▸ hv
    exact ⟨z,hz,w,hw,fun h=>hne (he.symm.trans ((congrArg F h).trans hf))⟩
  · intro v hv;exact connectedComponentIn_eq hv
  · refine subset_antisymm ?_ (iUnion_subset hQW)
    intro v hv
    have hV:F v∈⋃i,B i:=(connectedComponentIn_subset (F⁻¹'(⋃i,B i)) z₀) (hW ▸ hv)
    obtain ⟨i,hi⟩:=mem_iUnion.1 hV
    let D:=connectedComponentIn (F⁻¹'B i) v
    have hDW:D⊆W:=by rw[hWz _ hv];exact connectedComponentIn_mono _ (preimage_mono (subset_iUnion B i))
    have hD:F ''D=B i:=actual_iterate_full_component_surj hd c (hB _).1 (hB _).2.1
      (hB _).2.2.1 (hB _).2.2.2 s _ hi
    obtain ⟨u,hu,he⟩:=hD.symm ▸ hb i
    let k:κ:=⟨i,⟨u,hDW hu,he⟩⟩
    have hEq:D=Q k:=connectedComponentIn_eq hu
    exact mem_iUnion.2 ⟨k,hEq ▸ mem_connectedComponentIn hi⟩

/-- Noncut property of the true complete inverse bush at a
preimage tip when its unique target petal and actual selected
source inverse are univalent there on the full petal. -/
theorem actual_univalent_inverse_bush_tip_noncut {d s:ℕ}(hd:2≤d){c:ℂ}
    {ι:Type}[Fintype ι](B:ι→Set ℂ)(b:ι→ℂ)(hb:∀i,b i∈B i)
    (hB:∀i,IsCompact (B i)∧IsConnected (B i)∧IsPreconnected (B i)ᶜ∧(B i).Nontrivial)
    {W:Set ℂ}(hWc:IsPreconnected W){z₀:ℂ}(hz₀:z₀∈W)
    (hW:W=connectedComponentIn (((criticalIter d c)^[s])⁻¹'(⋃i,B i)) z₀)
    {i₀:ι}{x w:ℂ}(hx:x∈B i₀)(hw:w∈W)(hFw:(criticalIter d c)^[s] w=x)
    (hUnique:∀i,x∈B i→B i=B i₀)(hNC:IsPreconnected (B i₀\{x}))
    (hBij:BijOn ((criticalIter d c)^[s]) (connectedComponentIn (((criticalIter d c)^[s])⁻¹'B i₀) w) (B i₀)):
    IsPreconnected (W\{w}):=by
  let F:=((criticalIter d c)^[s])
  let P:=connectedComponentIn (F⁻¹'B i₀) w
  have hwB:F w∈B i₀:=by change (criticalIter d c)^[s] w∈B i₀;rw[hFw];exact hx
  have hwP:w∈P:=mem_connectedComponentIn hwB
  have hPC:IsCompact P:=(actual_inverse_component_compact_full hd c (hB _).1 (hB _).2.2.1 hwB).1
  have hPNC:IsPreconnected (P\{w}):=noncut_transfer_compact_image hPC
    (return_continuous d c s).continuousOn hBij.injOn hBij.image_eq hwP (hFw.symm ▸ hNC)
  obtain ⟨κ,hκ,j,Q,hQ,hUnion⟩:=actual_overlapping_inverse_petals hd B b hb hB hz₀ hW
  letI:Fintype κ:=hκ
  have hInc:∀k,w∈Q k→Q k=P:=by
    intro k hwQ
    have hxB:x∈B (j k):=by rw[←(hQ k).2.2.2.2.2.1,←hFw];exact mem_image_of_mem _ hwQ
    rw[(hQ k).2.2.2.2.2.2 w hwQ,hUnique _ hxB]
  obtain ⟨k₀,hk₀⟩:=mem_iUnion.1 (hUnion ▸ hw)
  have h₀:Q k₀=P:=hInc _ hk₀
  rw[hUnion]
  exact actual_finite_single_petal_noncut Q (fun k=>(hQ k).2.1) (fun k=>(hQ k).2.2.1.isPreconnected)
    (fun k=>(hQ k).2.2.2.2.1) (hUnion ▸ hWc) hk₀
    (fun k hk=>(hInc k hk).trans h₀.symm) (h₀.symm ▸ hPNC)

/-- In the genuinely normalized child return, the beta-side tip x
is a preimage of the marked return-fixed divider b. Therefore
its entire selected inverse bush tip w is noncut, provided the
true backward petal is univalent (as it is in the c-free beta
chain). This includes s=0, the original bush tip. -/
theorem actual_zero_model_bush_tip_noncut {d q s:ℕ}(hd:2≤d)(hq:0<q){c b x w:ℂ}
    (hc:c∈RepellingInfinite d)(P:MarkedReturnData d q c)(hb:b∈littleFill P.L)
    (hbx:criticalIter d c x=b)(hbFix:criticalIter d c b=b)(hx:x∈littleFill P.L)
    {A:ℝ}(hA:A∈landingAngles d hd c b)(hAP:(phaseAngle A)^(d^q)=phaseAngle A)
    {ι:Type}[Fintype ι](B:ι→Set ℂ)(mark:ι→ℂ)(hMark:∀i,mark i∈B i)
    (hB:∀i,IsCompact (B i)∧IsConnected (B i)∧IsPreconnected (B i)ᶜ∧(B i).Nontrivial)
    {i₀:ι}(hQ:B i₀=littleFill P.L)(hUnique:∀i,x∈B i→B i=B i₀)
    {W:Set ℂ}(hWc:IsPreconnected W){z₀:ℂ}(hz₀:z₀∈W)
    (hW:W=connectedComponentIn (((criticalIter d c)^[s])⁻¹'(⋃i,B i)) z₀)
    (hw:w∈W)(hFw:(criticalIter d c)^[s] w=x)
    (hBij:BijOn ((criticalIter d c)^[s]) (connectedComponentIn (((criticalIter d c)^[s])⁻¹'B i₀) w) (B i₀)):
    IsPreconnected (W\{w}):=by
  have hFix:(criticalIter d c)^[q] b=b:=Function.iterate_fixed hbFix _
  have hxB:(criticalIter d c)^[q] x=b:=by
    rw[←Nat.sub_add_cancel hq,iterate_succ_apply,hbx]
    exact Function.iterate_fixed hbFix _
  have hNC:IsPreconnected (littleFill P.L\{x}):=
    actual_fixed_access_preimage_noncut (s:=1) hd hq hc P hb hx hFix (by simpa only[iterate_one] using hxB) hA hAP
  exact actual_univalent_inverse_bush_tip_noncut hd B mark hMark hB hWc hz₀ hW (hQ.symm ▸ hx) hw hFw hUnique (hQ.symm ▸ hNC) hBij

end GeneralMultibrot.ActualDLInverseBushTipNoncut
