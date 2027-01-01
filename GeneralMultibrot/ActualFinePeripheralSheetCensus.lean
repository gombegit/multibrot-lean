/-
Private all-degree Multibrot AL S4. The number of true rectangle
sheets whose lifts approach a designated fine island is its actual
peripheral degree. The chosen target representative is a genuine
completed ideal arc. The e explicit periodic lifted paths exhaust
all lifts entering that fine hole's true compact lower collar.
Thus physical landing/approach, not the coarse absolute degree,
determines the sheet count.
-/
module
public import GeneralMultibrot.CanonicalActualProperPeripheralLift

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualFinePeripheralSheetCensus
set_option maxHeartbeats 1800000
abbrev J:=Ioo (0:I) 1

def approaches {X K:Set ℂ}(l:J→X):Prop:=
  ∀O∈𝓝ˢ K,∃η>0,∀t:J,(t.1:ℝ)<η→(l t:ℂ)∈O

/-- All genuine physical lifts of a fixed completed target arc are
enumerated by a complete regular family l. Exactly e of those lifts
have their lower end approaching the selected actual compact island.
The target phase and global lift remain fixed throughout. -/
theorem actual_fine_peripheral_sheet_census {X Y K:Set ℂ}{N:Filter ℂ}
    {P Q T R F θ:ℂ→ℂ}{h k:ℝ}{e:ℤ}(he:0<e)
    (A:UniversalEnd X (𝓝ˢ K) θ P h)(B:AF Y N Q k)
    (Fm:MapsTo F X Y)(Fc:IsCoveringMap Fm.restrict)
    (Rd:DifferentiableOn ℂ R (S k))(Tm:MapsTo T (S h) (S k))(Rm:MapsTo R (S k) (S h))
    (RT:∀z∈S h,R (T z)=z)(TR:∀z∈S k,T (R z)=z)
    (Te:∀z∈S h,Q (T z)=F (P z))(Re:∀z∈S k,F (P (R z))=Q z)
    (Tp:∀z∈S h,T (z+1)=T z+e)
    (Tlow:∀ε>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<ε)
    (Rlow:∀ε>0,∃δ>0,∀z∈S k,z.im<δ→(R z).im<ε)
    {J₀ J₁:Set ℝ}(α:ProperIdealPath k 0 k J₀ J₁){m:ℕ}(l:Fin m→J→X)
    (hlc:∀i,Continuous (l i))(hlF:∀i t,F (l i t)=Q (α.path t.1))
    (hlI:∀t:J,Injective fun i=>l i t)
    (hlFull:∀(t:J)(z:X),F z=Q (α.path t.1)→∃i:Fin m,l i t=z):
    {i:Fin m|approaches (K:=K) (l i)}.ncard=e.toNat:=by
  classical
  let u (i:Fin e.toNat)(t:I):ℂ:=α.path t+(i.val:ℂ)
  have hu (i:Fin e.toNat)(t:I)(ht:t∈J):u i t∈S k:=by
    simpa [u] using CanonicalIdeal.add_mem (α.interior t ht) (i.val:ℤ)
  let b:Fin e.toNat→J→X:=fun i t=>⟨P (R (u i t.1)),A.af.maps (Rm (hu i t.1 t.2))⟩
  have hbC(i:Fin e.toNat):Continuous (b i):=by
    have huc:ContinuousOn (u i) J:=((α.path.continuous.add continuous_const).continuousOn)
    exact (continuousOn_iff_continuous_domRestrict.mp (A.af.diff.continuousOn.comp
      (Rd.continuousOn.comp huc (hu i)) (fun t ht=>Rm (hu i t ht)))).subtype_mk _
  have hbF(i:Fin e.toNat)(t:J):F (b i t)=Q (α.path t.1):=by
    change F (P (R (u i t.1)))=Q (α.path t.1)
    rw [Re _ (hu i t.1 t.2)]
    simpa [u] using B.per (α.interior t.1 t.2) (i.val:ℤ)
  have hLowPoint (δ:ℝ)(hδ:0<δ):∃t:J,(α.path t.1).im<δ:=by
    have hEv:∀ᶠ t:I in 𝓝 (0:I),(α.path t).im<δ:=
      (continuous_im.comp α.path.continuous).continuousAt.tendsto.eventually
      (gt_mem_nhds (by change (α.path 0).im<δ;rw [α.start.2];exact hδ))
    obtain ⟨η,hη,hBall⟩:=Metric.mem_nhds_iff.mp hEv
    let v:=min η 1/2
    have hv:0<v:=half_pos (lt_min hη one_pos)
    have hvη:v<η:=(half_lt_self (lt_min hη one_pos)).trans_le (min_le_left _ _)
    have hv1:v<1:=(half_lt_self (lt_min hη one_pos)).trans_le (min_le_right _ _)
    let t:I:=⟨v,hv.le,hv1.le⟩
    have ht:t∈ball (0:I) η:=by change dist v (0:ℝ)<η;simpa [Real.dist_eq,abs_of_pos hv] using hvη
    exact ⟨⟨t,hv,hv1⟩,hBall ht⟩
  obtain ⟨ε,hε,hP⟩:=A.af.inj
  obtain ⟨δ,hδ,hR⟩:=Rlow ε hε
  obtain ⟨tLow,htLow⟩:=hLowPoint δ hδ
  have hIm(i:Fin e.toNat)(t:J):(u i t.1).im=(α.path t.1).im:=by simp [u]
  have hbLow(i:Fin e.toNat):(R (u i tLow.1)).im<ε:=hR _ (hu i _ tLow.2) (by rw [hIm i tLow];exact htLow)
  have hLowInj:Injective (fun i=>b i tLow):=by
    intro i j heq
    obtain ⟨n,hn⟩:=hP _ (Rm (hu i _ tLow.2)) _ (Rm (hu j _ tLow.2)) (hbLow i) (hbLow j)
      (congrArg Subtype.val heq)
    have hT:=congrArg T hn
    rw [TR _ (hu j _ tLow.2),actual_peripheral_lift_int_shift Tp _ (Rm (hu i _ tLow.2)) n,
      TR _ (hu i _ tLow.2)] at hT
    have he:=congrArg Complex.re hT
    simp [u,Complex.mul_re] at he
    have hE:(j.val:ℤ)=(i.val:ℤ)+n*e:=by
      exact_mod_cast (show (j.val:ℝ)=(i.val:ℝ)+(n:ℝ)*(e:ℝ) from by linarith)
    have hi:(0:ℤ) ≤ (i.val:ℤ):=by omega
    have hj:(0:ℤ) ≤ (j.val:ℤ):=by omega
    have hie:(i.val:ℤ)<e:=by omega
    have hje:(j.val:ℤ)<e:=by omega
    have hM:=congrArg (fun n:ℤ=>n%e) hE
    rw [Int.add_mul_emod_self_right,Int.emod_eq_of_lt hi hie,Int.emod_eq_of_lt hj hje] at hM
    exact Fin.ext (by omega)
  letI:PreconnectedSpace J:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hbI(t:J):Injective (fun i=>b i t):=by
    intro i j heq
    have h:=Fc.eq_of_comp_eq (hbC i) (hbC j)
      (funext fun v=>Subtype.ext ((hbF i v).trans (hbF j v).symm)) t heq
    exact hLowInj (congrFun h tLow)
  let tJ:J:=tLow
  have hBase(i:Fin e.toNat):∃j:Fin m,l j tJ=b i tJ:=hlFull tJ (b i tJ) (hbF i tJ)
  choose f hf using hBase
  have hEq(i:Fin e.toNat):l (f i)=b i:=Fc.eq_of_comp_eq (hlc _) (hbC _)
    (funext fun t=>Subtype.ext ((hlF _ t).trans (hbF _ t).symm)) tJ (hf i)
  have hfi:Injective f:=by
    intro i j heq
    apply hbI tJ
    change b i tJ=b j tJ
    rw [←hf i,←hf j,heq]
  let Good:Set (Fin m):={i|approaches (K:=K) (l i)}
  have hApproach(i:Fin e.toNat):approaches (K:=K) (b i):=by
    intro O hO
    obtain ⟨ε,hε,hLow⟩:=A.af.low O hO
    obtain ⟨δ,hδ,hRL⟩:=Rlow ε hε
    have hEv:∀ᶠ t:I in 𝓝 (0:I),(α.path t).im<δ:=
      (continuous_im.comp α.path.continuous).continuousAt.tendsto.eventually
        (gt_mem_nhds (by change (α.path 0).im<δ;rw [α.start.2];exact hδ))
    obtain ⟨r,hr,hBall⟩:=Metric.mem_nhds_iff.mp hEv
    refine ⟨r,hr,fun t ht=>hLow _ (Rm (hu i _ t.2)) (hRL _ (hu i _ t.2) ?_)⟩
    rw [hIm i t]
    apply hBall
    change dist (t.1:ℝ) (0:ℝ)<r
    simpa [Real.dist_eq,abs_of_nonneg t.1.2.1] using ht
  have hGoodRange:range f⊆Good:=by
    rintro _ ⟨i,rfl⟩
    change approaches (K:=K) (l (f i));rw [hEq i];exact hApproach i
  have hGoodBack:Good⊆range f:=by
    intro j hj
    obtain ⟨τ,hτ,hτh,_,δ,hδ,hCount⟩:=actual_peripheral_deck_eq_physical_fiber he A.af B Tm Rm RT TR Te Re Tp Tlow Rlow (h/2) (half_pos A.af.h_pos)
    obtain ⟨O,hO,hOnto⟩:=A.onto τ hτ
    obtain ⟨η,hη,hjO⟩:=(show approaches (K:=K) (l j) from hj) O hO
    obtain ⟨δ',hδ',hRL⟩:=Rlow τ hτ
    have hEv:∀ᶠ t:I in 𝓝 (0:I),(α.path t).im<min δ δ':=
      (continuous_im.comp α.path.continuous).continuousAt.tendsto.eventually
        (gt_mem_nhds (by change (α.path 0).im<min δ δ';rw [α.start.2];exact lt_min hδ hδ'))
    obtain ⟨r,hr,hrB⟩:=Metric.mem_nhds_iff.mp hEv
    let s₀:=min η (min r 1)/2
    have hMin:0<min η (min r 1):=lt_min hη (lt_min hr one_pos)
    have hs₀:0<s₀:=half_pos hMin
    have huη:s₀<η:=(half_lt_self hMin).trans_le (min_le_left _ _)
    have hur:s₀<r:=(half_lt_self hMin).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hu1:s₀<1:=(half_lt_self hMin).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    let t:I:=⟨s₀,hs₀.le,hu1.le⟩
    let t':J:=⟨t,hs₀,hu1⟩
    have htB:t∈ball (0:I) r:=by change dist s₀ (0:ℝ)<r;simpa [Real.dist_eq,abs_of_pos hs₀] using hur
    have hLowα: (α.path t).im<min δ δ':=hrB htB
    let C:Set ℂ:={z|z∈P '' S τ∧F z=Q (α.path t)}
    let B₀:Fin e.toNat→ℂ:=fun i=>(b i t':ℂ)
    have hB₀I:Injective B₀:=fun i j heq=>hbI t' (Subtype.ext heq)
    have hSub:range B₀⊆C:=by
      rintro z ⟨i,rfl⟩
      refine ⟨⟨R (u i t),(?_ : R (u i t)∈S τ),rfl⟩,hbF i t'⟩
      exact ⟨(Rm (hu i t t'.2)).1,
        hRL _ (hu i t t'.2) (by rw [show (u i t).im=(α.path t).im from hIm i t'];exact hLowα.trans_le (min_le_right _ _))⟩
    have hCf:C.Finite:=by
      refine (Set.finite_range (fun i:Fin m=>(l i t':ℂ))).subset ?_
      rintro z ⟨⟨r,hr,rfl⟩,heq⟩
      let x:X:=⟨P r,A.af.maps ⟨hr.1,hr.2.trans hτh⟩⟩
      obtain ⟨i,hi⟩:=hlFull t' x heq
      exact ⟨i,congrArg (fun z:X=>z.1) hi⟩
    have hCN:C.ncard=e.toNat:=hCount _ (α.interior t t'.2) (hLowα.trans_le (min_le_left _ _))
    have hB₀C:range B₀=C:=eq_of_subset_of_ncard_le hSub (by rw [hCN,Set.ncard_range_of_injective hB₀I];simp) hCf
    have hjColl:(l j t':ℂ)∈P '' S τ:=by
      have hh:=hOnto ⟨hjO t' huη,(l j t').2⟩
      rwa [min_eq_left hτh.le] at hh
    have hjC:(l j t':ℂ)∈C:=⟨hjColl,hlF j t'⟩
    obtain ⟨i,hi⟩:=show (l j t':ℂ)∈range B₀ from hB₀C.symm ▸ hjC
    have hi':b i t'=l j t':=Subtype.ext hi
    have hji:f i=j:=hlI t' (by change l (f i) t'=l j t';rw [hEq i];exact hi')
    exact ⟨i,hji⟩
  have hEqual:Good=range f:=hGoodBack.antisymm hGoodRange
  change Good.ncard=e.toNat
  rw [hEqual,Set.ncard_range_of_injective hfi]
  simp


/-- No actual lift aimed at a different target flower can approach
this selected compact fine hole: continuity near the true cap and
disjoint compact target holes force different low collars. This is
the zero-count alternative in AL S4. -/
theorem actual_no_wrong_target_sheet {D X Y K K' K'' : Set ℂ} {G:ℂ→ℂ}
    (hD:IsOpen D)(hK:K⊆D)(hK' : IsCompact K')(hK'' : IsCompact K'')
    (hDis:Disjoint K' K'')(hG:ContinuousOn G D)(hGK:MapsTo G K K')
    (l:J→X)(r:J→Y)(hEq:∀t:J,G (l t)=r t)
    (hr:approaches (K:=K'') r):¬approaches (K:=K) l:=by
  intro hl
  obtain ⟨U,V,hU,hV,hK'U,hK''V,hUV⟩:=normal_separation hK'.isClosed hK''.isClosed hDis
  let W:=D∩G ⁻¹'U
  have hW:IsOpen W:=hG.isOpen_inter_preimage hD hU
  have hKW:K⊆W:=fun z hz=>⟨hK hz,hK'U (hGK hz)⟩
  obtain ⟨a,ha,hA⟩:=hl W (hW.mem_nhdsSet.mpr hKW)
  obtain ⟨b,hb,hB⟩:=hr V (hV.mem_nhdsSet.mpr hK''V)
  let v:=min a (min b 1)/2
  have hvMin:0<min a (min b 1):=lt_min ha (lt_min hb one_pos)
  have hv:0<v:=half_pos hvMin
  have hva:v<a:=(half_lt_self hvMin).trans_le (min_le_left _ _)
  have hvb:v<b:=(half_lt_self hvMin).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hv1:v<1:=(half_lt_self hvMin).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let t:I:=⟨v,hv.le,hv1.le⟩
  let t':J:=⟨t,hv,hv1⟩
  have hGU:G (l t')∈U:=(hA t' hva).2
  exact disjoint_left.mp hUV (hEq t' ▸ hGU) (hB t' hvb)

end GeneralMultibrot.ActualFinePeripheralSheetCensus
