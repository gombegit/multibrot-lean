/- Actual DL geometry cohort. Exact original source units archived and independently recoverable. -/
module
public import GeneralMultibrot.ActualDLWindowMarginNineteen
public import GeneralMultibrot.ActualDLPhysicalWindowFromModel
public import GeneralMultibrot.ActualDLModelWindowChain
public import GeneralMultibrot.ActualDLPhysicalFatWindowContacts
public import GeneralMultibrot.RepellingLandingMotion
public import GeneralMultibrot.ActualDLAllTimeTreeTransfer
public import GeneralMultibrot.ActualDLThinInversePetalFamily
public import GeneralMultibrot.ActualDLSewnFatThinRegistry
public import GeneralMultibrot.ActualDLRecordPadding
public import GeneralMultibrot.BoundedWidth
public import GeneralMultibrot.ActualDLFatPrefixMissedContacts
public import GeneralMultibrot.ActualDLFatThinEndpointGeometry
public import GeneralMultibrot.ActualDLObstacleContacts
public import GeneralMultibrot.ActualDLSewnFatPrefixGeometry
public import GeneralMultibrot.ActualDLSewnObstacleFromPhysical
public import GeneralMultibrot.ActualDLPhysicalFatPrefixGeometry
public import GeneralMultibrot.ActualDLWindowClosureAlignment
public import GeneralMultibrot.ActualDLNestedFatTerminal
public import GeneralMultibrot.ActualDLPhysicalWindowBand
@[expose] public section
noncomputable section

/- Source unit: ActualDLCompletePhysicalLongWindow; original SHA256 19eed7a9565edc52f0449d75cab92620b57989e1c5b7a21ee4af4d9837ebdccf -/
section
/-
The actual complete d^s outside marker family and the deepest
physical behind-window for the genuine long bounded-turn return.
All marker positions are derived in the same normalized Context,
using the exact periodic endpoint lattice and the true complete
backward beta chain. This theorem needs no symbolic tuning or
affine ordinary angular return hypothesis.
-/
open Set Function Topology Filter Complex
open GeneralMultibrot.ActualDLWindowMarginNineteen GeneralMultibrot.ActualDLPhysicalWindowFromModel
open GeneralMultibrot.ActualDLNormalizedWindowGeometry GeneralMultibrot.ActualDLModelWindowChain
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLPhysicalMarkerPairs
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLPhysicalFatWindowContacts
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualDLCompletePhysicalLongWindow
set_option maxHeartbeats 2500000

theorem actual_complete_physical_long_window {d p q s:ℕ}{hd:2≤d}{c a:ℂ}
    (C:Context d p q hd c a)(ha:a∈RepellingInfinite d)(hq:2≤q)(hs:3*q+10≤s)
    (V:ℕ→RaySector hd a){U B A:ℝ}(hU:U<0)(hB:0<B)
    (hV0:(V 0).x=C.J C.b)
    (hV0Fix:criticalIter d a (V 0).x=(V 0).x)(hV0ne:(V 0).x≠0)
    (hMu:cycleMultiplier d a (V 0).x 1≠0)
    (hA:A∈landingAngles d hd a (V 0).x)(hAP:(phaseAngle A)^(d^q)=phaseAngle A)
    (hAL:∀t,(V t).A=U/(d:ℝ)^t)(hBL:∀t,(V t).B=B/(d:ℝ)^t)
    (hStep:∀t,criticalIter d a (V (t+1)).x=(V t).x)
    (hNe:∀t,(V t).x≠(V (t+1)).x)
    {E:Set ℂ}(hEG:E⊆filledJuliaSet d a)(hEM:MapsTo (criticalIter d a) E E)(haE:a∈E)
    (hBase:(V 1).x∈E)(hBaseDis:Disjoint E (V 1).reg)
    (R:ℕ→Set ℂ)(hR0:R 0⊆E)(hRn:∀t,(R t).Nontrivial)(hRG:∀t,R t⊆filledJuliaSet d a)
    (hRStep:∀t,criticalIter d a ''R (t+1)=R t)
    (hRWin:∀t,R t∩closure (V (t+1)).reg={(V (t+1)).x})
    (hRNest:∀t,R t⊆closure (V t).reg):
    let X:=C.H.symm ''(((criticalIter d a)^[s])⁻¹'E)
    let k:=2*q+2
    ∃P:MarkedSector C 1 (V 1),∃G:Fin (d^s)→RaySector hd c,∃W:RaySector hd c,
      (G ⟨0,by exact Nat.pow_pos (by omega:0<d)⟩).x=C.H.symm (V (s+1)).x∧
      Injective (fun i=>(G i).x)∧
      (∀i,(G i).x∈X∧Disjoint X (G i).reg∧closure (G i).reg∩X={(G i).x}∧
        (criticalIter d c)^[p*s] (G i).x=P.S.x∧
        (phaseAngle (G i).A)^(d^(p*s))=phaseAngle P.S.A)∧
      (∀i,(G i).x≠W.x)∧W.x∈X∧C.H W.x=(V k).x∧
      C.H ''(X∩W.reg)=((criticalIter d a)^[s])⁻¹'E∩(V k).reg∧
      C.H ''(X∩W.opp.reg)=((criticalIter d a)^[s])⁻¹'E∩(V k).opp.reg∧
      (X∩W.reg).Nonempty∧(X∩W.opp.reg).Nonempty∧
      StrictMono (fun i=>(G i).A)∧(∀i,(G i).A<(G ⟨0,by
        exact Nat.pow_pos (by omega:0<d)⟩).A+1)∧
      (G ⟨18,by have:36<d^s:=(actual_long_window_marker_bound hd hq hs).1;omega⟩).A<W.B∧
      W.A+1<(G ⟨d^s-18,by have:36<d^s:=(actual_long_window_marker_bound hd hq hs).1;omega⟩).A:=by
  let f:=criticalIter d a
  let k:=2*q+2
  let Em:=f^[s] ⁻¹'E
  have hq0:0<q:=by omega
  have hD:0<(d:ℝ):=by positivity
  have hM:2*18<d^s:=(actual_long_window_marker_bound hd hq hs).1
  have hk:k≤s:=(actual_long_window_marker_bound hd hq hs).2
  have hk0:0<k:=by dsimp[k];omega
  have hVret:∀t,f^[t] (V t).x=(V 0).x:=by
    intro t
    induction t with
    | zero=>rfl
    | succ t ih=>rw[iterate_succ_apply,show f (V (t+1)).x=(V t).x from hStep t];exact ih
  have hA1:(V 1).A<0:=by rw[hAL];exact div_neg_of_neg_of_pos hU (pow_pos hD _)
  have hB1:0<(V 1).B:=by rw[hBL];exact div_pos hB (pow_pos hD _)
  have hReg:∀j:ℕ,f^[j] a≠(V 1).x:=by
    intro j h
    have hper:orbitPoint d a (orbitPoint d a (V 1).x 1) 1=orbitPoint d a (V 1).x 1:=by
      change f (f (V 1).x)=f (V 1).x
      rw[show f (V 1).x=(V 0).x from hStep 0];exact hV0Fix
    have hNo:=critical_orbit_cannot_meet_preperiodic ha one_pos hper (j+1)
    apply hNo
    change f^[j+1] 0=(V 1).x
    rw[iterate_succ_apply,show f 0=a from criticalIter_zero (by omega:0<d) a]
    exact h
  have hUeq:(V 0).A=U:=by rw[hAL];simp
  have hBeq:(V 0).B=B:=by rw[hBL];simp
  obtain ⟨hWideL,hWideR⟩:=actual_deep_fixed_portrait_window_margin hd hq0 hs ha.1 hV0ne hV0Fix hMu hA hAP
    (hUeq ▸ (V 0).Al) (hBeq ▸ (V 0).Bl) hU hB
  have hWL:(V k).A*(d:ℝ)^s< -(18:ℝ)-1:=by rw[hAL];exact hWideL
  have hWR:(18:ℝ)<(V k).B*(d:ℝ)^s:=by rw[hBL];exact hWideR
  have hPrev:R (k-1)∩closure (V k).reg={(V k).x}:=by
    have he:k-1+1=k:=by omega
    simpa only[he] using hRWin (k-1)
  obtain ⟨Q,hQI,hQ,hQW,hW,hMatU,hMatV,hQO,hQ1,hRight,hLeft⟩:=
    actual_normalized_window_marker_geometry hd ha.1 (by decide:0<18) hM hk0 hk hEG hEM haE (V 1)
      hBase hBaseDis hA1 hB1 hReg hV0Fix (hNe 0).symm R hR0 hRn hRG hRStep (V k)
      (hVret k) hPrev (hRNest k) hWL hWR
  have hYI:(V 2).A∈Ioo (V 1).A (V 1).B:=by
    have heL:U/(d:ℝ)^2=(U/(d:ℝ)^1)/(d:ℝ):=by rw[div_div,←pow_succ]
    rw[hAL 2,hAL 1,hBL 1,heL]
    have hh:U/(d:ℝ)^1<0:=div_neg_of_neg_of_pos hU (pow_pos hD _)
    exact ⟨(lt_div_iff₀ hD).2 (by
      have hd1:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
      simpa only[mul_one] using mul_lt_mul_of_neg_left hd1 hh),
      (div_neg_of_neg_of_pos hh hD).trans (div_pos hB (pow_pos hD _))⟩
  have hEmG:Em⊆filledJuliaSet d a:=by
    have hPre:∀j:ℕ,f^[j] ⁻¹'filledJuliaSet d a=filledJuliaSet d a:=by
      intro j;induction j with
      | zero=>simp
      | succ j ih=>rw[iterate_succ',preimage_comp,preimage_filledJuliaSet hd,ih]
    exact (preimage_mono hEG).trans (hPre s).le
  obtain ⟨P,G,W,hGI,hG,hGW,hWX,hWImg,hWU,hWV,hPMatU,hPMatV,hGO,hG1,hGR,hGL⟩:=
    actual_physical_windows_of_normalized_geometry C (by decide:0<18) hM (V 1) (by rw[←hV0];exact hVret 1)
      (hNe 1) hYI (by rw[←hV0];exact hVret 2) (V 2).Al Q
      (fun i=>⟨(hQ i).1,(hQ i).2.1,(hQ i).2.2.1⟩) (V k) (by rw[←hV0];exact hVret k)
      hQI hQW hQO hQ1 hRight hLeft hEmG
      (fun i=>⟨(hQ i).2.2.2.1,(hQ i).2.2.2.2.1⟩) hW ⟨hMatU,hMatV⟩
  let i₀:Fin (d^s):=⟨0,Nat.pow_pos (by omega:0<d)⟩
  have hA₀:(Q i₀).A=(V (s+1)).A:=by
    rw[(hQ i₀).1,hAL 1,hAL (s+1)]
    simp only[i₀,Fin.val_mk,Nat.cast_zero,add_zero,pow_one,div_div,pow_succ,pow_zero,one_mul]
    rw[mul_comm (d:ℝ) ((d:ℝ)^s)]
  have hQ₀:(Q i₀).x=(V (s+1)).x:=tendsto_nhds_unique (hA₀ ▸ (Q i₀).Al) (V (s+1)).Al
  have hG₀:(G i₀).x=C.H.symm (V (s+1)).x:=by
    apply C.H.injective
    rw[C.H.apply_symm_apply,(hG i₀).2.2.2.1,hQ₀]
  have hX:C.H.symm ''Em=C.K∩C.H⁻¹'Em:=actual_context_model_subset C hEmG
  dsimp only
  rw[hX]
  exact ⟨P,G,W,hG₀,hGI,fun i=>⟨(hG i).1,(hG i).2.1,(hG i).2.2.1,(hG i).2.2.2.2.2.1,(hG i).2.2.2.2.2.2.1⟩,
    hGW,hWX,hWImg,hWU,hWV,hPMatU,hPMatV,hGO,hG1,hGR,hGL⟩

end GeneralMultibrot.ActualDLCompletePhysicalLongWindow
end

/- Source unit: ActualDLPhysicalChainTreeMembership; original SHA256 3c35b400cf025d318c914772404960765314f7531d9136c890768197f7f7c8ce -/
section
/- Physical source membership of the whole marked backward fat
chain, and of its selected noncentral neighboring petals in
the thinner source tree. This route uses the true component
and exact phase/strip residue, not a hypothetical all-level
pruning equivalence under arbitrary exterior conjugacy. -/
open Set Topology Function
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLActualTree
open GeneralMultibrot.ActualDLAllTimeTreeTransfer
namespace GeneralMultibrot.ActualDLPhysicalChainTreeMembership
set_option maxHeartbeats 2200000

/-- An actual further full preimage petal chain remains in the
selected whole inverse bush: connectedness and each true contact
propagate membership, never a degree argument. The same chain
lies in the selected pruned source whenever the target contains
its actual whole images. -/
theorem actual_chain_inside_selected_pruned_source {F:ℂ→ℂ}{B T K:Set ℂ}{x:ℂ}
    (hK:K=connectedComponentIn (F⁻¹'B) x)
    (R:ℕ→Set ℂ)(s:ℕ)(hR0:R 0⊆K)
    (hR:∀i,IsPreconnected (R i))(hTouch:∀i,(R i∩R (i+1)).Nonempty)
    (hImages:∀i≤s,F ''R i⊆B∩T):
    ∀i≤s,R i⊆K∩F⁻¹'T:=by
  have hRet:∀i≤s,R i⊆K:=by
    intro i
    induction i with
    | zero=>intro _;exact hR0
    | succ i ih=>
      intro hi
      obtain ⟨w,hw,hw'⟩:=hTouch i
      have hwK:=ih (Nat.le_of_succ_le hi) hw
      have hSub:R (i+1)⊆F⁻¹'B:=fun z hz=>(hImages _ hi (mem_image_of_mem F hz)).1
      have hwX:w∈connectedComponentIn (F⁻¹'B) x:=hK ▸ hwK
      have hComp:K=connectedComponentIn (F⁻¹'B) w:=hK.trans (connectedComponentIn_eq hwX)
      rw[hComp]
      exact (hR (i+1)).subset_connectedComponentIn hw' hSub
  exact fun i hi z hz=>⟨hRet i hi hz,(hImages i hi (mem_image_of_mem F hz)).2⟩

/-- Thin selection at one specified absolute residue of the
intermediate child return cannot remove any other true child
phase. All checked iterates remain in that other residue; no
assumption of locally connected Julia sets or external-chart
orientation enters this conclusion. -/
theorem actual_other_child_phase_retained {d n N:ℕ}{hd:2≤d}{c y z:ℂ}{A B P Q:ℝ}
    {K L T:Set ℂ}
    (G:Level (n:=n) hd c y A B K)(H:Level (n:=N) hd c z P Q L)
    (hNest:∀j:Fin N,H.W j⊆G.W ⟨j.val%n,Nat.mod_lt _ G.pos⟩)
    (i₀ l:ℕ)(hne:l%n≠i₀%n):
    ((criticalIter d c)^[l] ''K)∩T⊆Tree H n i₀ T:=by
  let f:=criticalIter d c
  intro v hv
  refine ⟨hv.2,?_⟩
  intro k j hj hBad
  obtain ⟨w,hw,rfl⟩:=hv.1
  have hM:f^[k*n] (f^[l] w)∈f^[(l%n)] ''K:=by
    rw[←iterate_add_apply]
    have h:=iterate_mem_phase_mod G hw (k*n+l)
    simpa only [Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod] using h
  let i:Fin n:=⟨l%n,Nat.mod_lt _ G.pos⟩
  have he:i=(⟨j.val%n,Nat.mod_lt _ G.pos⟩:Fin n):=
    actual_old_phase_strip_residue G i _ hM (hNest j hBad.1)
  exact hne ((congrArg Fin.val he).trans hj)

/-- For a noncentral backward-chain petal whose true image is
one of those retained child phases, the whole petal survives
in the actual pruned thin inverse source. -/
theorem actual_neighbor_chain_in_thin_source {d n N t:ℕ}{hd:2≤d}{c y z:ℂ}{A B P Q:ℝ}
    {K L T Kold R:Set ℂ}
    (G:Level (n:=n) hd c y A B K)(H:Level (n:=N) hd c z P Q L)
    (hNest:∀j:Fin N,H.W j⊆G.W ⟨j.val%n,Nat.mod_lt _ G.pos⟩)
    (i₀ l:ℕ)(hne:l%n≠i₀%n)
    (hR:R⊆Kold)(hImage:((criticalIter d c)^[t]) ''R⊆((criticalIter d c)^[l] '' K)∩T):
    R⊆Kold∩((criticalIter d c)^[t])⁻¹'(Tree H n i₀ T):=
  fun w hw=>⟨hR hw,actual_other_child_phase_retained G H hNest i₀ l hne (hImage (mem_image_of_mem _ hw))⟩

end GeneralMultibrot.ActualDLPhysicalChainTreeMembership
end

/- Source unit: ActualDLUniformPhysicalRegistrySize; original SHA256 f72dc0b23caa60018ef269ff2adff893bd4fb4a7b69f2489ac4556d3d8260646 -/
section
/- Exact finite registry budget for the actual degree-general
fat/thin and spiral selected prefix construction. All counts
are in relative return degrees; the absolute period never
enters this bound. -/
open Set Function
open scoped BigOperators
open GeneralMultibrot.ActualDLRealAttachment
namespace GeneralMultibrot.ActualDLUniformPhysicalRegistrySize
set_option maxHeartbeats 1700000

/-- The exact registry uses one genuine target side and one
actual deck residue, not all possible pairs of source angles. -/
theorem actual_sewn_registry_card_le {U:Set ℂ}{M:ℝ}{Dmax m:ℕ}
    {ι:Type*}[Fintype ι](Z:ι→SewnStandardObstacleData U M Dmax m)
    (d e:ℕ)(hTarget:∀i,(Z i).targetN≤d)(hDegree:∀i,(Z i).D≤e):
    Fintype.card (sewnObstacleRegistryIndex Z)≤Fintype.card ι*d*e:=by
  classical
  change Fintype.card (Σi:ι,Fin (Z i).targetN × Fin (Z i).D)≤_
  rw[Fintype.card_sigma]
  calc
    (∑i:ι,Fintype.card (Fin (Z i).targetN × Fin (Z i).D))=
        ∑i:ι,(Z i).targetN*(Z i).D:=by simp
    _≤∑i:ι,d*e:=Finset.sum_le_sum (fun i _=>Nat.mul_le_mul (hTarget i) (hDegree i))
    _=Fintype.card ι*d*e:=by simp [Nat.mul_assoc]

/-- Four fat petals and the true full inverse petals of two
thin bushes: repeated labels are permitted and harmless.
The source component count is the actual finite fiber count. -/
theorem actual_fat_thin_index_card_le {ι₀ ι₁:Type*}[Fintype ι₀][Fintype ι₁]
    {b e:ℕ}(h₀:Nat.card ι₀≤b*e)(h₁:Nat.card ι₁≤b*e):
    Fintype.card (Fin 4 ⊕ (ι₀ ⊕ ι₁))≤4+2*b*e:=by
  rw[Nat.card_eq_fintype_card] at h₀ h₁
  simp only [Fintype.card_sum,Fintype.card_fin]
  rw [Nat.mul_assoc]
  omega

def localTimeMax (b:ℕ):ℕ:=max (b*(4*b+10)) (2*b^3)
def degreeMax (d b:ℕ):ℕ:=d^localTimeMax b
def dyadicMax (d b:ℕ):ℕ:=d*localTimeMax b
def registryMax (d b:ℕ):ℕ:=(4+2*b*degreeMax d b)*d*degreeMax d b


/-- The selected return and BOTH true twice-petal wave returns
fit the one bounded-type relative time. The third level is
retained even for arbitrarily large fixed b. -/
theorem actual_uniform_relative_time_bound {b p q r s:ℕ}
    (hb:0<b)(hp:p≤b)(hq:q≤b)(hr:r≤b)(hs:s≤4*q+10):
    s*p≤localTimeMax b∧2*p*q≤localTimeMax b∧2*p*q*r≤localTimeMax b:=by
  have hs':s≤4*b+10:=by omega
  have hsp:s*p≤b*(4*b+10):=by simpa only [Nat.mul_comm] using Nat.mul_le_mul hs' hp
  have hW:2*p*q*r≤2*b^3:=by
    have h:=Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp) hq) hr
    simpa only [pow_succ,pow_zero,one_mul,Nat.mul_assoc] using h
  have hb':1≤b:=by omega
  have hW':2*p*q≤2*b^3:=by
    calc
      2*p*q≤2*p*q*b:=by simpa only [mul_one] using Nat.mul_le_mul_left (2*p*q) hb'
      _≤2*b^3:=by
        have h:=Nat.mul_le_mul_right b (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp) hq)
        simpa only [pow_succ,pow_zero,one_mul,Nat.mul_assoc] using h
  exact ⟨hsp.trans (le_max_left _ _),hW'.trans (le_max_right _ _),hW.trans (le_max_right _ _)⟩


/-- Elementary degree-to-dyadic conversion with a bound depending
solely on the polynomial degree and bounded relative level. -/
theorem actual_relative_dyadic_bound {d b t:ℕ}(hd:0<d)(ht:t≤localTimeMax b):
    d^t≤degreeMax d b∧(degreeMax d b:ℝ)≤2^(dyadicMax d b):=by
  have hPow:d^t≤degreeMax d b:=Nat.pow_le_pow_right hd ht
  have hd₂:d≤2^d:=Nat.lt_two_pow_self.le
  have hD:degreeMax d b≤2^dyadicMax d b:=by
    unfold degreeMax dyadicMax
    rw[pow_mul]
    exact Nat.pow_le_pow_left hd₂ _
  exact ⟨hPow,by exact_mod_cast hD⟩

theorem actual_uniform_fat_thin_registry_size {U:Set ℂ}{M:ℝ}{d b m:ℕ}
    {ι₀ ι₁:Type*}[Fintype ι₀][Fintype ι₁]
    (Z:Fin 4⊕(ι₀⊕ι₁)→SewnStandardObstacleData U M (degreeMax d b) m)
    (h₀:Nat.card ι₀≤b*degreeMax d b)(h₁:Nat.card ι₁≤b*degreeMax d b)
    (hTarget:∀i,(Z i).targetN=d):
    Fintype.card (sewnObstacleRegistryIndex Z)≤registryMax d b:=by
  have hCard:=actual_fat_thin_index_card_le h₀ h₁
  exact (actual_sewn_registry_card_le Z d (degreeMax d b) (fun i=>(hTarget i).le) (fun i=>(Z i).dLe)).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hCard))

end GeneralMultibrot.ActualDLUniformPhysicalRegistrySize
end

/- Source unit: ActualDLFiniteFatMissedContacts; original SHA256 363383c7b8849ba70c9416efd24d874c0e1cacc4dcce3a94522d4ea215dd90c9 -/
section
/- Every missed actual fat petal has genuinely distinct start and
terminal attachment sectors. The prefix may hit an obstacle at
either endpoint; only the missed case needs sector witnesses. -/
open Set Filter Topology Function
open GeneralMultibrot.ActualDLFatThinEndpointGeometry GeneralMultibrot.ActualDLObstacleContacts
open GeneralMultibrot.ActualDLMaximalPruning
namespace GeneralMultibrot.ActualDLFatPrefixMissedContacts
set_option maxHeartbeats 1200000

theorem actual_missed_fat_pair_contacts_finite {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {T B:Set ℂ}(hT:IsCompact T)(hTc:IsPreconnected T)(hTG:T⊆filledJuliaSet d c)
    (hB:IsCompact B)(hBc:IsPreconnected B)(hBT:B⊆T)
    (P:ℕ→Set ℂ)(w:ℕ→ℂ)(hP0:P 0⊆B)
    (hP:∀t,IsCompact (P t)∧IsPreconnected (P t))
    (hTouch:∀t,P t∩P (t+1)={w t})(hDis:∀s t,s+2≤t→Disjoint (P s) (P t))
    (hBP:∀t,0<t→B∩P t⊆{w (t-1)})
    (t:ℕ)(ht:0<t)(hPT:∀s≤t,P s⊆T)(W:RaySector hd c)(hW:W.x=w t)
    (hWin:P t∩closure W.reg={w t})(hne:w (t-1)≠w t)
    (hAtt:Attached hd c (P t)){x y:ℂ}(hx:x∈B\P t)(hy:y∈T\P t)
    (hyW:y∈closure W.reg):
    ∃R S:RaySector hd c,R.x=w (t-1)∧S.x=w t∧R.x≠S.x∧
      x∈R.reg∧y∈S.reg∧R.x∈P t∧S.x∈P t∧Disjoint (P t) R.reg∧Disjoint (P t) S.reg∧
      closure R.reg∩P t={R.x}∧closure S.reg∩P t={S.x}:=by
  obtain ⟨C,hC⟩:=actual_fat_preceding_chain P w hB hBc hP0 hP hTouch hDis hBP
  obtain ⟨hCC,hCc,hBC,hPrev,hEq,hCcontact⟩:=hC t
  have hCT:C t⊆T:=by
    rw[hEq]
    exact union_subset hBT (iUnion₂_subset fun s hs=>hPT s hs.le)
  have hw₁:w (t-1)∈C t∩P t:=(hCcontact ht).symm ▸ mem_singleton _
  obtain ⟨R,hR,hxR,hRdis,hRcl⟩:=actual_subcontinuum_attachment_contact hc hTG hCC hCc hCT (hPT t le_rfl)
    hw₁ (hCcontact ht) ⟨hBC hx.1,hx.2⟩ hAtt
  have hw₂:w t∈P t:=(hTouch t |>.symm ▸ mem_singleton _).1
  obtain ⟨S,hS,hyS,hSdis,hScl⟩:=actual_behind_window_endpoint_contact hc W hT hTc hTG (hPT t le_rfl)
    (hW.symm ▸ hw₂) (hW.symm ▸ hWin) hAtt hy hyW
  have hS':S.x=w t:=hS.trans hW
  exact ⟨R,S,hR,hS',fun he=>hne (hR.symm.trans (he.trans hS')),hxR,hyS,hR.symm ▸ hw₁.2,hS'.symm ▸ hw₂,
    hRdis,hSdis,by rw[hR];exact hRcl,by rw[hS',←hW];exact hScl⟩

end GeneralMultibrot.ActualDLFatPrefixMissedContacts
end

/- Source unit: ActualDLSewnFiniteFatPrefixGeometry; original SHA256 53519b9266df84d5ae598c9b8f974b4b47068c0951cdf9ae3a492084b4000a1c -/
section
/- Actual original fat-chain and terminal closed-window geometry
suffice for every missed obstacle in a sewn prefix. The initial
or terminal point is allowed to lie on a fat obstacle; only
the missed case extracts two genuine distinct attaching sectors.
No independently selected endpoint ordinary marks. -/
open Set Function Topology
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLSewnObstacleFromPhysical
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLFatPrefixMissedContacts
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualFilledEndData
namespace GeneralMultibrot.ActualDLSewnFatPrefixGeometry
set_option maxHeartbeats 1800000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- The actual chain/closed-window geometry at the four fat
obstacles, with all selected physical continuum and boundary
incidences retained. The four actual indices can be chosen
q−1,q+1,2q−1,2q+1. -/
structure FiniteFatPrefixGeometry {d:ℕ}(hd:2≤d)(c:ℂ)(T B:Set ℂ) where
  C:ℕ→Set ℂ
  w:ℕ→ℂ
  V:Fin 4→RaySector hd c
  t:Fin 4→ℕ
  tPos:∀i,0<t i
  Bcompact:IsCompact B
  Bconnected:IsPreconnected B
  BT:B⊆T
  C0:C 0⊆B
  Cgeom:∀t,IsCompact (C t)∧IsConnected (C t)∧IsPreconnected (C t)ᶜ∧(C t).Nontrivial
  Csub:∀i:Fin 4,∀s≤t i,C s⊆T
  touch:∀t,C t∩C (t+1)={w t}
  disj:∀s t,s+2≤t→Disjoint (C s) (C t)
  baseTouch:∀t,0<t→B∩C t⊆{w (t-1)}
  vertex:∀i,(V i).x=w (t i)
  window:∀i,C (t i)∩closure (V i).reg={w (t i)}
  distinct:∀i,w (t i-1)≠w (t i)
  attached:∀i,Attached hd c (C (t i))

/-- Genuine missed-fat sewn prefix endpoint certificates, on the
same given original-plane physical initial and terminal points.
A terminal on the final petal does not require a strict-side mark
for that petal. -/
theorem actual_sewn_finite_fat_prefix_missed_contacts {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {Y K T B:Set ℂ}(A:FilledEnd Y K)
    (hT:IsCompact T)(hTp:IsPreconnected T)(hTG:T⊆filledJuliaSet d c)(hTK:T⊆K)
    (G:FiniteFatPrefixGeometry hd c T B)
    {M:ℝ}{Dmax m:ℕ}{ι:Type*}(Z:ι→SewnStandardObstacleData A.D M Dmax m)(F:Fin 4→ι)
    (hZK:∀i,(Z (F i)).K=A.H ''G.C (G.t i))(hZT:∀i,(Z (F i)).T=A.H ''T)
    {γ:Curve Ipar ℂ}(P:PhysicalPrefix A.D γ)
    {x y:ℂ}(hx:x∈B)(hy:y∈T)(hxP:P.g 0=A.H x)(hyP:P.g 1=A.H y)
    (hyWin:∀i,y∈closure (G.V i).reg):
    ∀i,¬P.hits (Z (F i)).K→Nonempty ((Z (F i)).Endpoints (P.g 0) (P.g 1)):=by
  intro i hNo
  have hxNo:x∉G.C (G.t i):=by
    intro h
    exact hNo ⟨0,by simp,by rw[hxP,hZK];exact mem_image_of_mem _ h⟩
  have hyNo:y∉G.C (G.t i):=by
    intro h
    exact hNo ⟨1,by simp,by rw[hyP,hZK];exact mem_image_of_mem _ h⟩
  obtain ⟨R,S,_,_,hne,hxR,hyS,hRk,hSk,hDisR,hDisS,hClR,hClS⟩:=
    actual_missed_fat_pair_contacts_finite hc hT hTp hTG G.Bcompact G.Bconnected G.BT G.C G.w G.C0
      (fun t=>⟨(G.Cgeom t).1,(G.Cgeom t).2.1.isPreconnected⟩) G.touch G.disj G.baseTouch
      (G.t i) (G.tPos i) (G.Csub i) (G.V i) (G.vertex i) (G.window i) (G.distinct i) (G.attached i)
      (show x∈B\G.C (G.t i) from ⟨hx,hxNo⟩) (show y∈T\G.C (G.t i) from ⟨hy,hyNo⟩) (hyWin i)
  rw[hxP,hyP]
  exact actual_sewn_obstacle_endpoints_from_physical hc A (G.Cgeom _).1 (G.Cgeom _).2.1 (G.Cgeom _).2.2.1
    (G.Cgeom _).2.2.2 (G.Csub i _ le_rfl) hTK hTG (Z (F i)) (hZK i) (hZT i)
    R S hRk hSk hne hDisR hClR hDisS hClS ⟨G.BT hx,hxNo⟩ hxR ⟨hy,hyNo⟩ hyS

end GeneralMultibrot.ActualDLSewnFatPrefixGeometry
end

/- Source unit: ActualDLPhysicalFiniteFatPrefixGeometry; original SHA256 b5117ada3105e200437908e393661ee0f92bbc0aa53fc8e326487097579ea4f3 -/
section
/- The literal normalized fat chain, physical marked window
transfer and actual whole inverse source tree give the entire
sewn fat registry endpoint geometry. No assumed original-side
sector labels or physical endpoint choices. -/
open Set Function Topology
open GeneralMultibrot.ActualDLSewnFatPrefixGeometry GeneralMultibrot.ActualDLPhysicalFatWindowContacts
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLModelWindowChain
open GeneralMultibrot.ActualDLPhysicalMarkerPairs
open GeneralMultibrot.ActualDLMaximalPruning
namespace GeneralMultibrot.ActualDLPhysicalFatPrefixGeometry
set_option maxHeartbeats 1700000

/-- All genuine physical fat test sets and terminal windows from
a single normalized beta-side chain and its actual global phase
chart. Containment in the selected pruned inverse tree is supplied
by actual component membership, not assumed equality of whole
global bouquets with their normalized residue. -/
theorem actual_finite_fat_prefix_geometry_from_model {d p q:ℕ}{hd:2≤d}{c a:ℂ}(C:Context d p q hd c a)
    {T B:Set ℂ}(hB:IsCompact B)(hBc:IsPreconnected B)
    (hBT:C.H.symm ''B⊆T)
    (R:ℕ→Set ℂ)(V:ℕ→RaySector hd a)(W:(t:ℕ)→MarkedSector C t (V t))
    (hR0:R 0⊆B)(hR:∀t,IsCompact (R t)∧IsConnected (R t)∧IsPreconnected (R t)ᶜ∧(R t).Nontrivial)
    (hRG:∀t,R t⊆filledJuliaSet d a)
    (hTouch:∀t,R t∩R (t+1)={(V (t+1)).x})
    (hDis:∀s t,s+2≤t→Disjoint (R s) (R t))
    (hBP:∀t,0<t→B∩R t⊆{(V t).x})
    (hWin:∀t,R t∩(filledJuliaSet d a∩closure (V (t+1)).reg)={(V (t+1)).x})
    (hNe:∀t,(V t).x≠(V (t+1)).x)
    (hAtt:∀t,Attached hd c (C.H.symm ''R t))
    (t:Fin 4→ℕ)(ht:∀i,0<t i)
    (hRT:∀i:Fin 4,∀r≤t i,C.H.symm ''R r⊆T):
    ∃G:FiniteFatPrefixGeometry hd c T (C.H.symm ''B),
      G.C=(fun t=>C.H.symm ''R t)∧G.w=(fun t=>(W (t+1)).S.x)∧G.t=t∧
      ∀i,G.V i=(W (t i+1)).S:=by
  let P:ℕ→Set ℂ:=fun t=>C.H.symm ''R t
  let w:ℕ→ℂ:=fun t=>(W (t+1)).S.x
  have hw(t:ℕ):C.H.symm (V (t+1)).x=w t:=by dsimp[w];rw[←(W (t+1)).xImage];simp
  have hTouch₀(t:ℕ):P t∩P (t+1)={w t}:=by
    dsimp[P];rw[←image_inter C.H.symm.injective,hTouch,image_singleton,hw]
  have hDis₀:∀s t,s+2≤t→Disjoint (P s) (P t):=fun s t h=>Set.disjoint_image_of_injective C.H.symm.injective (hDis s t h)
  have hBP₀:∀t,0<t→(C.H.symm ''B)∩P t⊆{w (t-1)}:=by
    intro t ht
    dsimp[P]
    rw[←image_inter C.H.symm.injective]
    rintro z ⟨v,hv,rfl⟩
    have he:v=(V t).x:=mem_singleton_iff.1 (hBP t ht hv)
    rw[he]
    have ht':t-1+1=t:=by omega
    exact mem_singleton_iff.2 (ht' ▸ hw (t-1))
  have hPwin(t:ℕ):P t∩closure (W (t+1)).S.reg={w t}:=by
    ext z;constructor
    · rintro ⟨hzP,hzW⟩
      have hz:z∈C.K∩C.H⁻¹'R t:=actual_context_model_subset C (hRG t) ▸ hzP
      have hh:C.H z∈filledJuliaSet d a∩closure (V (t+1)).reg:=MarkedSector.closed_material (W (t+1)) ▸ mem_image_of_mem _ ⟨hz.1,hzW⟩
      have he:C.H z=(V (t+1)).x:=mem_singleton_iff.1 (hWin t ▸ (show C.H z∈R t∩_ from ⟨hz.2,hh⟩))
      exact mem_singleton_iff.2 (C.H.injective (he.trans (W (t+1)).xImage.symm))
    · intro hz
      have he:z=w t:=mem_singleton_iff.1 hz
      subst z
      refine ⟨(hTouch₀ t |>.symm ▸ mem_singleton _).1,?_⟩
      have hh:(W (t+1)).S.x∈closure (W (t+1)).S.reg∩filledJuliaSet d c:=((W (t+1)).S.closed_filled C.hc).symm ▸ Or.inr (mem_singleton _)
      exact hh.1
  have hne₀(i:Fin 4):w (t i-1)≠w (t i):=by
    have he:t i-1+1=t i:=by have:=ht i;omega
    dsimp[w];rw[he]
    intro he'
    exact hNe (t i) ((W (t i)).xImage.symm.trans ((congrArg C.H he').trans (W (t i+1)).xImage))
  have hP(t:ℕ):IsCompact (P t)∧IsConnected (P t)∧IsPreconnected (P t)ᶜ∧(P t).Nontrivial:=by
    obtain ⟨hRc,hRp,hRf,hRn⟩:=hR t
    refine ⟨hRc.image C.H.symm.continuous,C.H.symm.isConnected_image.mpr hRp,?_,hRn.image C.H.symm.injective⟩
    dsimp[P];rw[←Set.image_compl_eq C.H.symm.bijective];exact C.H.symm.isPreconnected_image.mpr hRf
  exact ⟨⟨P,w,fun i=>(W (t i+1)).S,t,ht,hB.image C.H.symm.continuous,
    C.H.symm.isPreconnected_image.mpr hBc,hBT,image_mono hR0,hP,hRT,hTouch₀,hDis₀,hBP₀,fun _=>rfl,
    fun i=>hPwin _,hne₀,fun i=>hAtt _⟩,rfl,rfl,rfl,fun _=>rfl⟩

end GeneralMultibrot.ActualDLPhysicalFatPrefixGeometry
end

/- Source unit: ActualDLNoSpiralEndpointFromBand; original SHA256 3473a533fdc080598c5ed0367fc461343495b513b4321568a898a1ceecffd452 -/
section
/-
The literal H4 bounded-turn terminal point is in the closed
deepest physical window and hence behind all four chosen fat
obstacles, including possible equality at their terminal tip.
The actual selected prefix endpoints and inflated whole bush
membership are retained. No hypothesis of local connectivity
or global boundary extension is used.
-/
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLPhysicalMarkerPairs
open GeneralMultibrot.ActualDLModelWindowChain GeneralMultibrot.ActualDLWindowClosureAlignment
open GeneralMultibrot.ActualDLNestedFatTerminal GeneralMultibrot.ActualDLPhysicalWindowBand
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLSewnFatPrefixGeometry
open GeneralMultibrot.ExteriorWinding
namespace GeneralMultibrot.ActualDLNoSpiralEndpointFromBand
set_option maxHeartbeats 1500000

theorem actual_nonspiral_terminal_behind_fat_windows {d p q k:ℕ}{hd:2≤d}{c a:ℂ}
    (C:Context d p q hd c a)(V:ℕ→RaySector hd a)(W:∀t:ℕ,MarkedSector C t (V t))
    (hNest:∀t,closure (V (t+1)).reg∩filledJuliaSet d a⊆closure (V t).reg∩filledJuliaSet d a)
    {X M:Set ℂ}(hXK:X⊆C.K)(hMG:M⊆filledJuliaSet d a)
    (P:RaySector hd c)(hx:P.x∈X)(hX:C.H P.x=(V k).x)
    (hImg:C.H ''(X∩P.reg)=M∩(V k).reg)
    {θ φ:ℂ→ℂ}(E:ExteriorPair X φ θ)
    {γ:ℝ→ℂ}{y z:ℂ}(hy:y∈X)
    (hγ:Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 y))
    (hOut:∀ᶠ t in 𝓝[>] (0:ℝ),γ t∈Xᶜ)
    (hOrd:Tendsto (θ∘γ) (𝓝[>] (0:ℝ)) (𝓝 z))
    (hBand:∀w:ℝ→ℂ,Tendsto w (𝓝[>] 0) (𝓝 z)→
      (∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior)→∀ᶠ t in 𝓝[>] (0:ℝ),φ (w t)∈P.reg):
    ∀t≤k,y∈closure (W t).S.reg:=by
  have hInv:∀ᶠ t in 𝓝[>] (0:ℝ),φ (θ (γ t))=γ t:=hOut.mono fun t ht=>E.right _ ht
  have hExt:∀ᶠ t in 𝓝[>] (0:ℝ),θ (γ t)∈exterior:=hOut.mono fun t ht=>E.theta_maps ht
  have hyP:y∈closure P.reg:=actual_window_terminal_closed hγ hOrd hInv hExt hBand
  have hyW:y∈closure (W k).S.reg:=actual_restricted_window_closed_terminal C (V k) P (W k)
    hXK hMG hx hX hImg hy hyP
  exact actual_physical_terminal_in_all_earlier_windows C V W hNest (hXK hy) hyW

end GeneralMultibrot.ActualDLNoSpiralEndpointFromBand
end
