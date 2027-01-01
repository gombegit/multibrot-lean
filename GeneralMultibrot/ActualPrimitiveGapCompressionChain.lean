/- Actual finite marked physical gap topology: endpoint replacement, annular proper triviality, true free gaps, actual nontrivial leaf detection and genuine quotient projected exclusions. Original drafts SHA archived. -/
module
public import GeneralMultibrot.ActualPrimitiveSegmentClassChain
public import GeneralMultibrot.ActualPrimitiveTrivialGapCompression
public import GeneralMultibrot.CanonicalDiskCompression
public import GeneralMultibrot.PrimitiveProperHomotopyTails
public import GeneralMultibrot.ActualPrimitivePhysicalLeafWalkChain
public import GeneralMultibrot.ActualPrimitivePhysicalGapPaths
public import GeneralMultibrot.ActualPrimitiveOmittedGapChain
@[expose] public section
/- Preserved original source: ActualPrimitiveFiniteGapPatching.lean -/
section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.ActualPrimitiveProperClassEquiv GeneralMultibrot.ActualPrimitivePhysicalGapPaths
namespace GeneralMultibrot.ActualPrimitiveFiniteGapPatching
set_option maxHeartbeats 3500000
local notation "I"=>unitInterval

/-- A proper physical path can be changed on one true compact
subinterval by a continuous fixed-endpoint physical homotopy.
The resulting full homotopy is proper because outside this
compact subinterval it is literally the original path. -/
theorem actual_patch_proper_gap {Y:Set ℂ}(g:J→Y)(hg:IsProperMap g)
    {a b:ℝ}(ha:0<a)(hab:a<b)(hb:b<1)
    (B:C(I×I,ℂ))(hB:∀s t,B (s,t)∈Y)
    (h0:∀t:I,B (0,t)=(g ⟨a+(t:ℝ)*(b-a),by nlinarith [mul_nonneg t.2.1 (sub_nonneg.2 hab.le)],by nlinarith [mul_nonneg (sub_nonneg.2 t.2.2) (sub_nonneg.2 hab.le)]⟩:ℂ))
    (hEnds:∀s:I,B (s,0)=(g ⟨a,ha,hab.trans hb⟩:ℂ)∧B (s,1)=(g ⟨b,ha.trans hab,hb⟩:ℂ)):
    ∃g':J→Y,PHom g g'∧
      (∀t:J,(t:ℝ)∉Icc a b→ g' t=g t)∧
      (∀t:J,∀ht:(t:ℝ)∈Icc a b,
        (g' t:ℂ)=B (1,⟨((t:ℝ)-a)/(b-a),div_nonneg (sub_nonneg.2 ht.1) (sub_pos.2 hab).le,
          (div_le_one (sub_pos.2 hab)).2 (by linarith [ht.2])⟩)):=by
  classical
  let x:J→ℝ:=fun t=>(t:ℝ)
  let C:Set (I×J):={w|x w.2∈Icc a b}
  let A:Set (I×J):={w|x w.2≤a}
  let D:Set (I×J):={w|b≤x w.2}
  have hx:Continuous x:=continuous_subtype_val
  have hCc:IsClosed C:=isClosed_Icc.preimage (hx.comp continuous_snd)
  have hAc:IsClosed A:=isClosed_Iic.preimage (hx.comp continuous_snd)
  have hDc:IsClosed D:=isClosed_Ici.preimage (hx.comp continuous_snd)
  let r:C→I:=fun w=>⟨(x w.val.2-a)/(b-a),div_nonneg (sub_nonneg.2 w.2.1) (sub_pos.2 hab).le,
    (div_le_one (sub_pos.2 hab)).2 (by linarith [w.2.2])⟩
  have hr:Continuous r:=by unfold r;fun_prop
  let f:I×J→Y:=g∘Prod.snd
  let G:I×J→Y:=fun q=>if hq:q∈C then ⟨B (q.1,r ⟨q,hq⟩),hB _ _⟩ else f q
  have hGC:ContinuousOn G C:=by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun w:C=>G w.val)
    have he:(fun w:C=>G w.val)=(fun w:C=>⟨B (w.val.1,r w),hB _ _⟩):=by
      funext w;dsimp [G];rw [dif_pos w.property]
    rw [he]
    exact (B.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk hr)).subtype_mk _
  have hAeq:EqOn G f A:=by
    intro q hq
    by_cases hqC:q∈C
    · have he:x q.2=a:=le_antisymm hq hqC.1
      have hr0:r ⟨q,hqC⟩=0:=Subtype.ext (by change (x q.2-a)/(b-a)=0;rw [he,sub_self,zero_div])
      apply Subtype.ext
      dsimp only [G];rw [dif_pos hqC,hr0]
      change B (q.1,0)=(f q:ℂ)
      rw [(hEnds q.1).1]
      exact congrArg (fun w:J=>(g w:ℂ)) (Subtype.ext he.symm)
    · exact dif_neg hqC
  have hDeq:EqOn G f D:=by
    intro q hq
    by_cases hqC:q∈C
    · have he:x q.2=b:=le_antisymm hqC.2 hq
      have hr1:r ⟨q,hqC⟩=1:=Subtype.ext (by change (x q.2-a)/(b-a)=1;rw [he,div_self (sub_ne_zero.2 hab.ne')])
      apply Subtype.ext
      dsimp only [G];rw [dif_pos hqC,hr1]
      change B (q.1,1)=(f q:ℂ)
      rw [(hEnds q.1).2]
      exact congrArg (fun w:J=>(g w:ℂ)) (Subtype.ext he.symm)
    · exact dif_neg hqC
  have hf:Continuous f:=hg.continuous.comp continuous_snd
  have hCover:A∪C∪D=univ:=by
    ext q
    change ((x q.2≤a∨x q.2∈Icc a b)∨b≤x q.2)↔True
    constructor
    · simp
    · intro _
      rcases le_or_gt (x q.2) a with ha|ha
      · exact Or.inl (Or.inl ha)
      · rcases le_or_gt (x q.2) b with hb|hb
        · exact Or.inl (Or.inr ⟨ha.le,hb⟩)
        · exact Or.inr hb.le
  have hG:Continuous G:=by
    apply continuousOn_univ.1
    rw [←hCover]
    exact ((hf.continuousOn.congr hAeq).union_of_isClosed hGC hAc hCc).union_of_isClosed
      (hf.continuousOn.congr hDeq) (hAc.union hCc) hDc
  have hComp: IsCompact C:=by
    have hT:IsCompact (x ⁻¹' Icc a b):=by
      rw [Subtype.isCompact_iff,Subtype.image_preimage_coe]
      rw [inter_eq_right.2 (show Icc a b⊆J from fun z hz=>⟨ha.trans_le hz.1,hz.2.trans_lt hb⟩)]
      exact isCompact_Icc
    have hEq:C=(univ:Set I)×ˢ(x ⁻¹' Icc a b):=by ext z;simp [C]
    rw [hEq]
    exact isCompact_univ.prod hT
  have hGp:IsProperMap G:=by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hG,fun K hK=>?_⟩
    have hBound:IsCompact (C∪((univ:Set I)×ˢ(g ⁻¹' K))):=hComp.union (isCompact_univ.prod (hg.isCompact_preimage hK))
    refine hBound.of_isClosed_subset (hK.isClosed.preimage hG) ?_
    intro q hq
    by_cases hqC:q∈C
    · exact Or.inl hqC
    · right
      refine ⟨trivial,?_⟩
      change G q∈K at hq
      change f q∈K
      simpa only [G,dif_neg hqC] using hq
  let g':J→Y:=fun t=>G (1,t)
  have hG0(t:J):G (0,t)=g t:=by
    by_cases ht:(0,t)∈C
    · apply Subtype.ext
      dsimp only [G];rw [dif_pos ht]
      change B (0,r ⟨(0,t),ht⟩)=(g t:ℂ)
      rw [h0]
      apply congrArg (fun z:J=>(g z:ℂ))
      apply Subtype.ext
      change a+((x t-a)/(b-a))*(b-a)=x t
      rw [div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne')];ring
    · exact dif_neg ht
  refine ⟨g',⟨G,hGp,hG0,fun _=>rfl⟩,?_,?_⟩
  · intro t ht
    change G (1,t)=g t
    exact dif_neg ht
  · intro t ht
    change (G (1,t):ℂ)=_
    have htc:(1,t)∈C:=ht
    rw [show G (1,t)=⟨B (1,r ⟨(1,t),htc⟩),hB _ _⟩ from dif_pos htc]

/-- A finite collection of pairwise interior-disjoint compact
height intervals can all be replaced by their own fixed-endpoint
physical homotopies. The terminal values are each exactly the
intended local replacement, and all other heights are unchanged. -/
theorem actual_patch_finite_proper_gaps {Y:Set ℂ}(g:J→Y)(hg:IsProperMap g)
    {m:ℕ}(a b:Fin m→ℝ)(hTime:∀i,0<a i∧a i<b i∧b i<1)
    (hDis:∀i j,i≠j→Disjoint (Icc (a i) (b i)) (Ioo (a j) (b j)))
    (B:Fin m→C(I×I,ℂ))(hB:∀i s t,B i (s,t)∈Y)
    (h0:∀(i:Fin m)(t:I),B i (0,t)=(g ⟨a i+(t:ℝ)*(b i-a i),
       by nlinarith [(hTime i).1,mul_nonneg t.2.1 (sub_nonneg.2 (hTime i).2.1.le)],
       by nlinarith [(hTime i).2.2,mul_nonneg (sub_nonneg.2 t.2.2) (sub_nonneg.2 (hTime i).2.1.le)]⟩:ℂ))
    (hEnds:∀(i:Fin m)(s:I),B i (s,0)=(g ⟨a i,(hTime i).1,(hTime i).2.1.trans (hTime i).2.2⟩:ℂ)∧
      B i (s,1)=(g ⟨b i,(hTime i).1.trans (hTime i).2.1,(hTime i).2.2⟩:ℂ)):
    ∃g':J→Y,PHom g g'∧IsProperMap g'∧
      (∀t:J,(∀i,(t:ℝ)∉Ioo (a i) (b i))→ g' t=g t)∧
      (∀(i:Fin m)(t:J),∀ht:(t:ℝ)∈Ioo (a i) (b i),
        (g' t:ℂ)=B i (1,⟨((t:ℝ)-a i)/(b i-a i),div_nonneg (sub_nonneg.2 ht.1.le) (sub_pos.2 (hTime i).2.1).le,
          (div_le_one (sub_pos.2 (hTime i).2.1)).2 (by linarith [ht.2])⟩)):=by
  classical
  have hInd(S:Finset (Fin m)):
      ∃g':J→Y,PHom g g'∧IsProperMap g'∧
      (∀t:J,(∀i∈S,(t:ℝ)∉Ioo (a i) (b i))→ g' t=g t)∧
      (∀i∈S,∀t:J,∀ht:(t:ℝ)∈Ioo (a i) (b i),
        (g' t:ℂ)=B i (1,⟨((t:ℝ)-a i)/(b i-a i),div_nonneg (sub_nonneg.2 ht.1.le) (sub_pos.2 (hTime i).2.1).le,
          (div_le_one (sub_pos.2 (hTime i).2.1)).2 (by linarith [ht.2])⟩)):=by
    induction S using Finset.induction_on with
    |empty=>exact ⟨g,phom_refl hg,hg,fun _ _=>rfl,by simp⟩
    |insert i S hi ih=>
      obtain ⟨g',hHom,hProper,hFixed,hPatch⟩:=ih
      have hOld(t:J)(ht:(t:ℝ)∈Icc (a i) (b i)):g' t=g t:=
        hFixed t (fun j hj=>fun he=>disjoint_left.1 (hDis i j (fun h=>hi (h.symm ▸ hj))) ht he)
      obtain ⟨g'',hStep,hOut,hAt⟩:=actual_patch_proper_gap g' hProper (hTime i).1 (hTime i).2.1 (hTime i).2.2
        (B i) (hB i) (by
          intro t
          rw [h0]
          congr 1
          symm
          apply hOld
          exact ⟨by nlinarith [mul_nonneg t.2.1 (sub_nonneg.2 (hTime i).2.1.le)],
            by nlinarith [mul_nonneg (sub_nonneg.2 t.2.2) (sub_nonneg.2 (hTime i).2.1.le)]⟩)
        (by
          intro s
          obtain ⟨hL,hR⟩:=hEnds i s
          rw [hL,hR,hOld _ ⟨le_rfl,(hTime i).2.1.le⟩,hOld _ ⟨(hTime i).2.1.le,le_rfl⟩]
          exact ⟨rfl,rfl⟩)
      have hProp:IsProperMap g'':=by
        obtain ⟨F,hF,hF0,hF1⟩:=hStep
        have hS:IsProperMap (fun t:J=>((1,t): I×J)):=by
          refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_const.prodMk continuous_id,fun C hC=>?_⟩
          have hZ:IsCompact (C∩Prod.fst ⁻¹' ({1}:Set I)):=
            hC.inter_right (isClosed_singleton.preimage continuous_fst)
          have he:(fun t:J=>((1,t): I×J)) ⁻¹' C=Prod.snd '' (C∩Prod.fst ⁻¹' ({1}:Set I)):=by
            ext t;constructor
            · intro ht;exact ⟨(1,t),⟨ht,by simp⟩,rfl⟩
            · rintro ⟨⟨s,u⟩,hu,rfl⟩
              have hs:s=1:=hu.2
              change (1,u)∈C
              exact hs ▸ hu.1
          rw [he];exact hZ.image continuous_snd
        convert hF.comp hS using 1
        funext t;exact (hF1 t).symm
      have hOutside(t:J)(ht:(t:ℝ)∉Ioo (a i) (b i)):g'' t=g' t:=by
        by_cases hC:(t:ℝ)∈Icc (a i) (b i)
        · rcases eq_or_lt_of_le hC.1 with he|he
          · apply Subtype.ext
            have hBase:((t:ℝ)-a i)/(b i-a i)=0:=by rw [←he,sub_self,zero_div]
            rw [hAt t hC,show (⟨((t:ℝ)-a i)/(b i-a i),by rw [hBase] <;> norm_num,by rw [hBase] <;> norm_num⟩:I)=0 from Subtype.ext hBase,(hEnds i 1).1]
            rw [hOld t hC];exact congrArg (fun z:J=>(g z:ℂ)) (Subtype.ext he)
          · have he':(t:ℝ)=b i:=by by_contra hn;exact ht ⟨he,lt_of_le_of_ne hC.2 hn⟩
            apply Subtype.ext
            have hBase:((t:ℝ)-a i)/(b i-a i)=1:=by rw [he',div_self (sub_ne_zero.2 (hTime i).2.1.ne')]
            rw [hAt t hC,show (⟨((t:ℝ)-a i)/(b i-a i),by rw [hBase] <;> norm_num,by rw [hBase] <;> norm_num⟩:I)=1 from Subtype.ext hBase,(hEnds i 1).2]
            rw [hOld t hC];exact congrArg (fun z:J=>(g z:ℂ)) (Subtype.ext he'.symm)
        · exact hOut t hC
      refine ⟨g'',phom_trans hHom hStep,hProp,?_,?_⟩
      · intro t ht
        rw [hOutside t (ht i (Finset.mem_insert_self _ _))]
        exact hFixed t (fun j hj=>ht j (Finset.mem_insert_of_mem hj))
      · intro j hj t ht
        rcases Finset.mem_insert.1 hj with rfl|hj
        · exact hAt t ⟨ht.1.le,ht.2.le⟩
        · have hNo:(t:ℝ)∉Ioo (a i) (b i):=
            fun ht'=>disjoint_left.1 (hDis i j (fun h=>hi (h.symm ▸ hj))) ⟨ht'.1.le,ht'.2.le⟩ ht
          rw [hOutside t hNo]
          exact hPatch j hj t ht
  obtain ⟨g',hHom,hPr,hF,hP⟩:=hInd Finset.univ
  exact ⟨g',hHom,hPr,fun t ht=>hF t (fun j _=>ht j),fun i=>hP i (Finset.mem_univ _)⟩

end GeneralMultibrot.ActualPrimitiveFiniteGapPatching

end

/- Preserved original source: ActualPrimitivePrimaryAnnulusTrivial.lean -/
section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.RouteArcCount
open GeneralMultibrot.PrimitiveProperHomotopyTails
namespace GeneralMultibrot.ActualPrimitivePrimaryAnnulusTrivial
set_option maxHeartbeats 2800000
local notation "I"=>unitInterval

theorem actual_primary_annulus_ptriv {W K Y:Set ℂ}
    (hWo:IsOpen W)(hWs:IsSimplyConnected W)(hWb:IsBounded W)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hKW:K⊆W)(hWY:W\K⊆Y)(hKY:Disjoint K Y)
    (g:J→Y)(hg:IsProperMap g)(hW:∀t,(g t:ℂ)∈W\K)
    (hStart:∀O:Set ℂ,IsOpen O→K⊆O→∃s>0,∀t:J,(t:ℝ)<s→(g t:ℂ)∈O)
    (hFinish:∀O:Set ℂ,IsOpen O→K⊆O→∃s>0,∀t:J,1-s<(t:ℝ)→(g t:ℂ)∈O):
    PTriv g:=by
  intro C hC
  let C₀:=Subtype.val '' C
  have hCc:IsCompact C₀:=hC.image continuous_subtype_val
  have hKC:K⊆C₀ᶜ:=by
    intro z hz
    rintro ⟨w,hw,rfl⟩
    exact disjoint_left.1 hKY hz w.2
  obtain ⟨D⟩:=actual_disk_compression hWo hWs hWb hK hKc hKf hKn hKW hCc.isClosed.isOpen_compl hKC
  let f:J→W:=fun t=>⟨g t,(hW t).1⟩
  have hf:Continuous f:=hg.continuous.subtype_val.subtype_mk _
  let H:I×J→Y:=fun p=>⟨D.H (p.1,f p.2),hWY ⟨(D.H _).2,D.preserve p.1 (f p.2) (hW p.2).2⟩⟩
  have hH:Continuous H:=(D.H.continuous.comp (continuous_fst.prodMk (hf.comp continuous_snd))).subtype_val.subtype_mk _
  have h0(t:J):H (0,t)=g t:=Subtype.ext (congrArg (fun z:W=>(z:ℂ)) (D.atZero (f t)))
  obtain ⟨r,hr,hR⟩:=hStart D.fixed D.fixedOpen D.coversK
  obtain ⟨s,hs,hS⟩:=hFinish D.fixed D.fixedOpen D.coversK
  have hLow(u:I)(t:J)(ht:(t:ℝ)<r):H (u,t)=g t:=
    Subtype.ext (congrArg (fun z:W=>(z:ℂ)) (D.eqOn u (f t) (hR t ht)))
  have hHigh(u:I)(t:J)(ht:1-s<(t:ℝ)):H (u,t)=g t:=
    Subtype.ext (congrArg (fun z:W=>(z:ℂ)) (D.eqOn u (f t) (hS t ht)))
  have hProper:IsProperMap H:=by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hH,fun B hB=>?_⟩
    let r':ℝ:=min r (1/4)
    let s':ℝ:=min s (1/4)
    have hr':0<r':=lt_min hr (by norm_num)
    have hs':0<s':=lt_min hs (by norm_num)
    let T:Set J:=Subtype.val ⁻¹' Icc r' (1-s')
    have hT:IsCompact T:=by
      rw [Subtype.isCompact_iff,Subtype.image_preimage_coe]
      rw [inter_eq_right.2 (show Icc r' (1-s')⊆J from fun z hz=>⟨hr'.trans_le hz.1,hz.2.trans_lt (by linarith)⟩)]
      exact isCompact_Icc
    have hBound:IsCompact ((univ:Set I)×ˢ(T∪g ⁻¹' B)):=
      isCompact_univ.prod (hT.union (hg.isCompact_preimage hB))
    refine hBound.of_isClosed_subset (hB.isClosed.preimage hH) ?_
    rintro ⟨u,t⟩ ht
    refine ⟨trivial,?_⟩
    by_cases hTt:t∈T
    · exact Or.inl hTt
    · right
      change ¬(t:ℝ)∈Icc r' (1-s') at hTt
      have hAlt:(t:ℝ)<r'∨1-s'<(t:ℝ):=by
        by_contra! hn;exact hTt hn
      rcases hAlt with h|h
      · change g t∈B
        rw [←hLow u t (h.trans_le (min_le_left _ _))]
        exact ht
      · change g t∈B
        rw [←hHigh u t (by linarith [min_le_left s (1/4:ℝ)])]
        exact ht
  refine ⟨fun t=>H (1,t),⟨H,hProper,h0,fun _=>rfl⟩,?_⟩
  intro t ht
  have hFin:(H (1,t):ℂ)∈C₀ᶜ:=D.final (f t)
  exact hFin ⟨H (1,t),ht,rfl⟩

end GeneralMultibrot.ActualPrimitivePrimaryAnnulusTrivial

end

/- Preserved original source: ActualPrimitiveFreeCompletedGap.lean -/
section
noncomputable section
open Set Topology Filter Complex Function
open GeneralMultibrot.RouteOrder GeneralMultibrot.ActualFiniteIslandWalk
open GeneralMultibrot.ActualPrimitiveRawContactPartition GeneralMultibrot.RouteArcCount
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths
namespace GeneralMultibrot.ActualPrimitiveFreeCompletedGap
set_option maxHeartbeats 2500000
variable {q:ℕ}{U:Set ℂ}{K:Fin q→Set ℂ}
variable (A:Arch ℂ (Option (Fin q)))
    (hA:∀e,A.isle e=endBoundary U K e)
    {P:Option (Fin q)→ℂ→ℂ}{h:Option (Fin q)→ℝ}
    (E:EndExhaustion (U:=U) (K:=K) P h)
local notation "Y"=>physicalDomain U K
local notation "I"=>unitInterval

include hA in
lemma actual_source_complement (z:ℂ):z∈Y↔∀e,z∉A.isle e:=by
  constructor
  · intro hz e he
    rw [hA] at he
    exact endBoundary_outside (U:=U) (K:=K) e he hz
  · intro hz
    constructor
    · by_contra hn
      apply hz none
      rw [hA]
      exact hn
    · intro hk
      obtain ⟨j,hj⟩:=mem_iUnion.1 hk
      apply hz (some j)
      rw [hA]
      exact hj

include hA E in
/-- A literal free interval of the physical leaf, completed on its
actual frontier points; the proper map and two arbitrarily deep
canonical low tails are consequences, not marking hypotheses. -/
theorem actual_free_completed_gap {g:ℝ→ℂ}{s t:ℝ}
    (hst:s<t)(hg:ContinuousOn g (Icc s t))
    (e f:Option (Fin q))(he:g s∈A.isle e)(hf:g t∈A.isle f)
    (hFree:∀y∈Ioo s t,∀i,g y∉A.isle i):
    ∃γ:C(I,ℂ), (∀u:I,γ u=g (s+(u:ℝ)*(t-s)))∧
      ∃hγ:∀u:I,u≠0→u≠1→γ u∈Y,
        γ 0∈endBoundary U K e∧γ 1∈endBoundary U K f∧
        g s∉A.intr e∧g t∉A.intr f∧
        IsProperMap (gapPath γ hγ)∧
        (∀ε>0,∃r>0,∀u:J,(u:ℝ)<r→(gapPath γ hγ u:ℂ)∈P e '' GeneralMultibrot.CanonicalQuadCore.S ε)∧
        (∀ε>0,∃r>0,∀u:J,1-r<(u:ℝ)→(gapPath γ hγ u:ℂ)∈P f '' GeneralMultibrot.CanonicalQuadCore.S ε):=by
  let a:I→ℝ:=fun u=>s+(u:ℝ)*(t-s)
  have ha:Continuous a:=by unfold a;fun_prop
  have haI:∀u:I,a u∈Icc s t:=by
    intro u
    exact ⟨by dsimp [a];nlinarith [mul_nonneg u.2.1 (sub_nonneg.2 hst.le)],
      by dsimp [a];nlinarith [mul_nonneg (sub_nonneg.2 u.2.2) (sub_nonneg.2 hst.le)]⟩
  let γ:C(I,ℂ):=⟨g∘a,hg.comp_continuous ha haI⟩
  have hγ:∀u:I,u≠0→u≠1→γ u∈Y:=by
    intro u h0 h1
    apply (actual_source_complement A hA _).2
    apply hFree
    have hu0:0<(u:ℝ):=lt_of_le_of_ne u.2.1 (fun hx=>h0 (Subtype.ext hx.symm))
    have hu1:(u:ℝ)<1:=lt_of_le_of_ne u.2.2 (fun hx=>h1 (Subtype.ext hx))
    exact ⟨by dsimp [a];nlinarith [mul_pos hu0 (sub_pos.2 hst)],
      by dsimp [a];nlinarith [mul_pos (sub_pos.2 hu1) (sub_pos.2 hst)]⟩
  have h0:γ 0∈endBoundary U K e:=by change g (s+0*(t-s))∈_;rw [zero_mul,add_zero,←hA];exact he
  have h1':γ 1=g t:=by change g (s+1*(t-s))=g t;congr 1;ring
  have h1:γ 1∈endBoundary U K f:=by
    rw [h1',←hA]
    exact hf
  have hEnds:=actual_free_gap_boundary hst hg he hf hFree
  obtain ⟨hL,hR⟩:=actual_gap_low_tails E γ hγ e f h0 h1
  exact ⟨γ,fun _=>rfl,hγ,h0,h1,hEnds.1,hEnds.2,
    actual_complete_gap_proper γ hγ (endBoundary_outside e h0) (endBoundary_outside f h1),hL,hR⟩

end GeneralMultibrot.ActualPrimitiveFreeCompletedGap

end

/- Preserved original source: ActualPrimitiveNontrivialPhysicalLeaf.lean -/
section
noncomputable section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot.RouteArcCount GeneralMultibrot.RouteOrder
open GeneralMultibrot.ActualFiniteIslandWalk GeneralMultibrot.ActualPrimitiveRawContactPartition
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.ActualPrimitiveProperClassEquiv
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.ActualPrimitiveFreeCompletedGap
open GeneralMultibrot.ActualPrimitiveTrivialGapCompression GeneralMultibrot.ActualPrimitiveFiniteGapPatching
open GeneralMultibrot.ActualPrimitivePrimaryAnnulusTrivial
namespace GeneralMultibrot.ActualPrimitiveNontrivialPhysicalLeaf
set_option maxHeartbeats 5000000
local notation "I"=>unitInterval
variable {q:ℕ}{U:Set ℂ}{K:Fin q→Set ℂ}
variable (A:Arch ℂ (Option (Fin q)))(hA:∀e,A.isle e=endBoundary U K e)
variable {P:Option (Fin q)→ℂ→ℂ}{h:Option (Fin q)→ℝ}
local notation "X"=>physicalDomain U K
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)(L:LowSystem H)(E:EndExhaustion (U:=U) (K:=K) P h)

include hA H E in
/-- The genuine filled-island partition of a whole physical leaf
must have a nontrivial proper source gap. The only geometrical
containments required are the literal original enlarged annulus and
its actual low primary collar. -/
theorem actual_nontrivial_leaf_has_gap {Y W K₀:Set ℂ}
    (hXY:X⊆Y)(hWo:IsOpen W)(hWs:IsSimplyConnected W)(hWb:IsBounded W)
    (hK:IsCompact K₀)(hKc:IsPreconnected K₀)(hKf:IsPreconnected K₀ᶜ)(hKn:K₀.Nontrivial)
    (hKW:K₀⊆W)(hWY:W\K₀⊆Y)(hKY:Disjoint K₀ Y)
    (g:J→Y)(hg:IsProperMap g)(hNon:¬PTriv g)
    (hStart:∀V:Set ℂ,IsOpen V→K₀⊆V→∃s>0,∀u:J,(u:ℝ)<s→(g u:ℂ)∈V)
    (hFinish:∀V:Set ℂ,IsOpen V→K₀⊆V→∃s>0,∀u:J,1-s<(u:ℝ)→(g u:ℂ)∈V)
    (G:ℝ→ℂ)(hG:∀u:J,G u=(g u:ℂ))
    {N:ℕ}{t:ℕ→ℝ}{l:ℕ→Option (Fin q)}{e:Fin q}
    (hN:0<N)(ht:StrictMonoOn t (Iic N))(htI:∀i≤N,t i∈J)
    (hAt:∀i≤N,G (t i)∈A.isle (l i))
    (hAlt:∀i<N,FreeGap A G t i∨MapsTo G (Icc (t i) (t (i+1))) (A.isle (l i)))
    (hl:l 0=some e)
    (hTail:∀u:J,(u:ℝ)∉Ioo (t 0) (t N)→(g u:ℂ)∈A.isle (some e))
    (hIsle:A.isle (some e)∩Y⊆W\K₀)
    (hColl:∀z:X,z∈GeneralMultibrot.PrimitiveActualLowSystem.O H L (some e)→(z:ℂ)∈W\K₀):
    ∃i<N,FreeGap A G t i∧∃γ:C(I,ℂ),
      (∀u:I,γ u=G (t i+(u:ℝ)*(t (i+1)-t i)))∧
      ∃hγ:∀u:I,u≠0→u≠1→γ u∈X,¬PTriv (gapPath γ hγ):=by
  classical
  by_contra hNo
  have htlt(i:Fin N):t i<t (i+1):=ht (show (i:ℕ)≤N from i.isLt.le) (show (i:ℕ)+1≤N from i.isLt) (by omega)
  have hInt(i:Fin N):Icc (t i) (t (i+1))⊆J:=fun z hz=>
    ⟨(htI i i.isLt.le).1.trans_le hz.1,hz.2.trans_lt (htI (i+1) i.isLt).2⟩
  have hGc:ContinuousOn G J:=by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hg.continuous.subtype_val).congr (fun u=>(hG u).symm)
  have hGap(i:Fin N)(hF:FreeGap A G t i):∃γ:C(I,ℂ),
      (∀u:I,γ u=G (t i+(u:ℝ)*(t (i+1)-t i)))∧
      ∃hγ:∀u:I,u≠0→u≠1→γ u∈X,
      ∃B:I×J→X,IsProperMap B∧(∀u,B (0,u)=gapPath γ hγ u)∧
        (∀u,B (1,u)∈O H L (l i))∧
        (∃r>0,∀s:I,∀u:J,(u:ℝ)<r→B (s,u)∈O H L (l i))∧
        (∃r>0,∀s:I,∀u:J,1-r<(u:ℝ)→B (s,u)∈O H L (l i))∧l i=l (i+1):=by
    obtain ⟨γ,hγeq,hγ,hγ0,hγ1,hB0,hB1,hPr,hLow,hHigh⟩:=actual_free_completed_gap A hA E (htlt i) (hGc.mono (hInt i)) _ _ (hAt i i.isLt.le) (hAt (i+1) i.isLt) hF
    have hTriv:PTriv (gapPath γ hγ):=by
      by_contra hn
      exact hNo ⟨i,i.isLt,hF,γ,hγeq,hγ,hn⟩
    obtain ⟨he,hB⟩:=actual_trivial_contraction H L (gapPath γ hγ) (l i) (l (i+1))
      (hLow (L.k _) (L.pos _)) (hHigh (L.k _) (L.pos _)) hTriv
    obtain ⟨B,hP,h0,h1,h2,h3⟩:=hB
    exact ⟨γ,hγeq,hγ,B,hP,h0,h1,h2,h3,he⟩
  have hStep(i:ℕ)(hi:i<N):l i=l (i+1):=by
    rcases hAlt i hi with hF|hStay
    · obtain ⟨γ,hγeq,hγ,B,hPrB,h0,h1,h2,h3,he⟩:=hGap ⟨i,hi⟩ hF
      exact he
    · exact (A.disj _ _ _ (hAt _ (by omega)) (hStay ⟨(htlt ⟨i,hi⟩).le,le_rfl⟩)).symm
  have hAll(i:ℕ)(hi:i≤N):l i=some e:=by
    induction i with
    | zero=>exact hl
    | succ i ih=>exact (hStep i (by omega)).symm.trans (ih (by omega))
  have hNear(u:J)(hu:(u:ℝ)∉Ioo (t 0) (t N)):(g u:ℂ)∈W\K₀:=hIsle ⟨hTail u hu,(g u).2⟩
  have hContact(k:ℕ)(hk:k≤N):(g ⟨t k,htI k hk⟩:ℂ)∈W\K₀:=by
    refine hIsle ⟨?_,(g _).2⟩
    rw [←hG,←hAll k hk]
    exact hAt k hk
  have hPath(i:Fin N):∃B:C(I×I,ℂ),
      (∀s u,B (s,u)∈Y)∧
      (∀u:I,B (0,u)=(g ⟨t i+(u:ℝ)*(t (i+1)-t i),
        hInt i ⟨by nlinarith [mul_nonneg u.2.1 (sub_nonneg.2 (htlt i).le)],
          by nlinarith [mul_nonneg (sub_nonneg.2 u.2.2) (sub_nonneg.2 (htlt i).le)]⟩⟩:ℂ))∧
      (∀s:I,B (s,0)=(g ⟨t i,htI i i.isLt.le⟩:ℂ)∧B (s,1)=(g ⟨t (i+1),htI _ i.isLt⟩:ℂ))∧
      ∀u:I,B (1,u)∈W\K₀:=by
    let a:I→J:=fun u=>⟨t i+(u:ℝ)*(t (i+1)-t i),hInt i ⟨by nlinarith [mul_nonneg u.2.1 (sub_nonneg.2 (htlt i).le)],
      by nlinarith [mul_nonneg (sub_nonneg.2 u.2.2) (sub_nonneg.2 (htlt i).le)]⟩⟩
    have ha:Continuous a:=by unfold a;fun_prop
    have hEq(u:I):(g (a u):ℂ)=G (t i+(u:ℝ)*(t (i+1)-t i)):=(hG _).symm
    have hA0:a 0=⟨t i,htI i i.isLt.le⟩:=Subtype.ext (by simp [a])
    have hA1:a 1=⟨t (i+1),htI _ i.isLt⟩:=Subtype.ext (by dsimp [a];ring)
    by_cases hf:FreeGap A G t i
    · obtain ⟨γ,hγeq,hγ,B,hBp,hB0,hB1,⟨r,hr,hR⟩,⟨s,hs,hS⟩,_⟩:=hGap i hf
      have hγY(u:I):γ u=(g (a u):ℂ):=(hγeq u).trans (hEq u).symm
      have hEnds:γ 0∈W\K₀∧γ 1∈W\K₀:=by
        rw [hγY,hγY,hA0,hA1]
        exact ⟨hContact i i.isLt.le,hContact _ i.isLt⟩
      obtain ⟨D,hD,hD0,hDE,hDU⟩:=actual_complete_gap_cutoff_homotopy hXY γ hγ
        ⟨hWY hEnds.1,hWY hEnds.2⟩ hEnds B hBp.continuous hB0
        (fun u=>hColl _ (hAll _ i.isLt.le ▸ hB1 u)) r s hr hs
        (fun v u hu=>hColl _ (hAll _ i.isLt.le ▸ hR v u hu))
        (fun v u hu=>hColl _ (hAll _ i.isLt.le ▸ hS v u hu))
      exact ⟨D,hD,fun u=>(hD0 u).trans (hγY u),fun v=>⟨(hDE v).1.trans ((hγY 0).trans (congrArg (fun u:J=>(g u:ℂ)) hA0)),
        (hDE v).2.trans ((hγY 1).trans (congrArg (fun u:J=>(g u:ℂ)) hA1))⟩,hDU⟩
    · have hStay:MapsTo G (Icc (t i) (t (i+1))) (A.isle (l i)):=(hAlt i i.isLt).resolve_left hf
      let B:C(I×I,ℂ):=⟨fun z=>g (a z.2),hg.continuous.subtype_val.comp (ha.comp continuous_snd)⟩
      refine ⟨B,fun _ _=>(g _).2,fun _=>rfl,fun _=>⟨congrArg (fun u:J=>(g u:ℂ)) hA0,congrArg (fun u:J=>(g u:ℂ)) hA1⟩,?_⟩
      intro u
      refine hIsle ⟨?_,(g _).2⟩
      rw [show B (1,u)=G (t i+(u:ℝ)*(t (i+1)-t i)) from hEq u,←hAll _ i.isLt.le]
      exact hStay ⟨by nlinarith [mul_nonneg u.2.1 (sub_nonneg.2 (htlt i).le)],
        by nlinarith [mul_nonneg (sub_nonneg.2 u.2.2) (sub_nonneg.2 (htlt i).le)]⟩
  choose B hB hB0 hBE hBU using hPath
  have hDis(i j:Fin N)(hne:i≠j):Disjoint (Icc (t i) (t (i+1))) (Ioo (t j) (t (j+1))):=by
    apply disjoint_left.2
    intro z hz hz'
    rcases lt_or_gt_of_ne hne with h|h
    · have hL:t (i+1)≤t j:=ht.monotoneOn i.isLt j.isLt.le (by omega)
      exact not_lt_of_ge (hz.2.trans hL) hz'.1
    · have hL:t (j+1)≤t i:=ht.monotoneOn j.isLt i.isLt.le (by omega)
      exact not_lt_of_ge (hL.trans hz.1) hz'.2
  obtain ⟨g',hHom,hPr,hFixed,hPatch⟩:=actual_patch_finite_proper_gaps g hg
    (fun i:Fin N=>t i) (fun i:Fin N=>t (i+1))
    (fun i=>⟨(htI i i.isLt.le).1,htlt i,(htI _ i.isLt).2⟩) hDis B hB hB0 hBE
  have hIn(u:J):(g' u:ℂ)∈W\K₀:=by
    by_cases hE:∃i:Fin N,(u:ℝ)∈Ioo (t i) (t (i+1))
    · obtain ⟨i,hi⟩:=hE
      rw [hPatch i u hi]
      exact hBU i _
    · rw [hFixed u (fun i hi=>hE ⟨i,hi⟩)]
      by_cases hu:(u:ℝ)∈Ioo (t 0) (t N)
      · have hEx:∃i≤N,t i≥(u:ℝ):=⟨N,le_rfl,hu.2.le⟩
        let j:=Nat.find hEx
        have hj:j≤N∧(u:ℝ)≤t j:=Nat.find_spec hEx
        have hj0:0<j:=by
          by_contra! hn
          have he:j=0:=by omega
          have hLe:=hj.2
          rw [he] at hLe
          exact (not_le_of_gt hu.1) hLe
        have hPrev:t (j-1)<(u:ℝ):=by
          by_contra! hn;exact not_lt_of_ge (Nat.find_min' hEx ⟨(by omega),hn⟩) (show j-1<j by omega)
        have hjEq:t j=(u:ℝ):=by
          rcases eq_or_lt_of_le hj.2 with he|he
          · exact he.symm
          · exact False.elim (hE ⟨⟨j-1,by omega⟩,hPrev,by simpa [show j-1+1=j by omega] using he⟩)
        have hEq:u=⟨t j,htI j hj.1⟩:=Subtype.ext hjEq.symm
        rw [hEq]
        exact hContact j hj.1
      · exact hNear _ hu
  have hL:∀V:Set ℂ,IsOpen V→K₀⊆V→∃s>0,∀u:J,(u:ℝ)<s→(g' u:ℂ)∈V:=by
    intro V hV hKV
    obtain ⟨r,hr,hR⟩:=hStart V hV hKV
    refine ⟨min r (t 0),lt_min hr (htI 0 (Nat.zero_le _)).1,fun u hu=>?_⟩
    rw [hFixed u (fun i hi=>not_lt_of_ge ((hu.trans_le (min_le_right _ _)).le.trans (ht.monotoneOn (Nat.zero_le _) i.isLt.le (Nat.zero_le _))) hi.1)]
    exact hR _ (hu.trans_le (min_le_left _ _))
  have hR:∀V:Set ℂ,IsOpen V→K₀⊆V→∃s>0,∀u:J,1-s<(u:ℝ)→(g' u:ℂ)∈V:=by
    intro V hV hKV
    obtain ⟨r,hr,hR⟩:=hFinish V hV hKV
    refine ⟨min r (1-t N),lt_min hr (sub_pos.2 (htI N le_rfl).2),fun u hu=>?_⟩
    have huN:t N<(u:ℝ):=by linarith [min_le_right r (1-t N)]
    rw [hFixed u (fun i hi=>not_lt_of_ge ((ht.monotoneOn i.isLt (le_rfl:N≤N) i.isLt).trans huN.le) hi.2)]
    exact hR _ (by linarith [min_le_left r (1-t N)])
  have hT:=actual_primary_annulus_ptriv hWo hWs hWb hK hKc hKf hKn hKW hWY hKY g' hPr hIn hL hR
  apply hNon
  intro C hC
  obtain ⟨g'',hHom',hAvoid⟩:=hT C hC
  exact ⟨g'',phom_trans hHom hHom',hAvoid⟩

end GeneralMultibrot.ActualPrimitiveNontrivialPhysicalLeaf

end

/- Preserved original source: ActualPrimitiveProjectedGapExclusion.lean -/
section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.PrimitiveCanonicalProperClass GeneralMultibrot.ActualPrimitiveTrimmedMarking
open GeneralMultibrot.ActualPrimitiveProperLiftClasses GeneralMultibrot.ActualPrimitiveProjectedNontrivial
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitiveProjectedSegmentClasses
namespace GeneralMultibrot.ActualPrimitiveProjectedGapExclusion
set_option maxHeartbeats 2800000

variable {d n:ℕ}{c:ℂ}{ι D A:Type}[Fintype ι]
variable {Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
variable (H:Sys Y N P h)(L:LowSystem H)(a:ι→ℝ)
variable {E:trimmed H L (fun _=>0)≃ₜtrimmed H L a}
local notation "F"=> (criticalIter d c)^[n]
local notation "V"=>trimmed H L a
local notation "X"=>physicalSource (d:=d) (c:=c) (n:=n) V

def originalTrimHomeomorph:V≃ₜY:=E.symm.trans (Homeomorph.setCongr (by
  ext z;exact ⟨fun hz=>hz.1,fun hz=>⟨hz,fun _ _ hw _=>hw.1⟩⟩))

def q (hd:2≤d):X→Y:=(originalTrimHomeomorph H L a (E:=E))∘physicalProjection (d:=d) (c:=c) (n:=n) V

theorem q_proper (hd:2≤d):IsProperMap (q H L a (E:=E) (d:=d) (c:=c) (n:=n) hd):=
  (originalTrimHomeomorph H L a (E:=E)).isProperMap.comp (actual_polynomial_projection_proper hd V)

variable {Ns:Option D→Filter ℂ}{Ps:Option D→ℂ→ℂ}{hs:Option D→ℝ}
variable (Hs:Sys (physicalSource (d:=d) (c:=c) (n:=n) (trimmed H L a)) Ns Ps hs)(Ls:LowSystem Hs)
    (b:A→Arc P h)(hneq:∀α β,α≠β→¬(b α).Eqv (b β))

/-- The literal projected path of the genuine physical source
segment, using the same chosen radial trim inverse. -/
lemma pulled_eq (hd:2≤d)(s:GenuineSegment Hs Ls):
    pulledPath H L a (E:=E) (physicalProjection (d:=d) (c:=c) (n:=n) V∘s.path)=
      q H L a (E:=E) (d:=d) (c:=c) (n:=n) hd∘s.path:=by funext t;exact Subtype.ext rfl

/-- Actual source nontriviality reflects through its genuine
regular polynomial covering and actual same radial homeomorphism.
Selected exclusions are then true support-class exclusions. -/
theorem actual_projected_gap_exclusion (hd:2≤d)(hV:V⊆(criticalValueSet d c n)ᶜ)
    (hYo:IsOpen Y)(s:GenuineSegment Hs Ls)(I:Finset A)
    (hOmit:∀α∈I,proj Hs Ls H L (q H L a (E:=E) (d:=d) (c:=c) (n:=n) hd) (q_proper H L a (E:=E) (d:=d) (c:=c) (n:=n) hd) b hneq hYo (mk Hs Ls s)≠some α):
    ¬PTriv (pulledPath H L a (E:=E) (physicalProjection (d:=d) (c:=c) (n:=n) V∘s.path))∧
    ∀α:I,¬∃B:MarkedPath (Y:=Y) (b α.val),B.path=pulledPath H L a (E:=E) (physicalProjection (d:=d) (c:=c) (n:=n) V∘s.path):=by
  have hEq:=pulled_eq H L a Hs Ls (E:=E) hd s
  refine ⟨?_,?_⟩
  · rw [hEq]
    exact actual_projected_marked_nontrivial hd V hV (originalTrimHomeomorph H L a (E:=E)) s.path s.proper.continuous s.nontriv
  · intro α hB
    obtain ⟨B,hPath⟩:=hB
    have hSel:=actual_marked_projected_path_selects Hs Ls H L (q H L a (E:=E) (d:=d) (c:=c) (n:=n) hd) (q_proper H L a (E:=E) (d:=d) (c:=c) (n:=n) hd)
      b hneq hYo s α.val B (hPath.trans hEq)
    exact hOmit α.val α.property hSel

end GeneralMultibrot.ActualPrimitiveProjectedGapExclusion

end
