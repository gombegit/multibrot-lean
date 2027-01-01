/- RECONSTRUCTED unverified. All older blocks of one literal retained
walk, including original ordered time restrictions and genuine newly
filled disk concatenations. -/
module
public import GeneralMultibrot.ActualPrimitiveOlderBlockIndices
public import GeneralMultibrot.ActualPrimitivePartitionedBlockConcAdjusted
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveOlderBlockIndices GeneralMultibrot.ActualPrimitivePartitionedBlockConcAdjusted
open GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk GeneralMultibrot.ActualPrimitiveCertifiedPhysicalWalk
open GeneralMultibrot.ActualPrimitiveRetainedPrefixRegular GeneralMultibrot.ActualPrimitivePhysicalCoarseBlocks
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.PrimitiveProperHomotopyTails
namespace GeneralMultibrot.ActualPrimitiveAllRawBlocks
set_option Elab.async false
set_option maxHeartbeats 3600000
local notation "I₀"=>unitInterval
variable {q:ℕ}{U:Set ℂ}{K:Fin q→Set ℂ}
variable {Ar:GeneralMultibrot.RouteOrder.Arch ℂ (Option (Fin q))}
variable {Prim:Set (Fin q)}{g:ℝ→ℂ}{e:Fin q}
variable (C:CertifiedWalk Ar (U:=U) (K:=K) Prim g e)(v:Fin q)(Old:Set (Fin q))
def vertex (j:Fin (C.W.n+1)):Fin q:=
  if h:j.val<C.W.n then C.W.src ⟨j.val,h⟩ else v
def older:Set (Fin (C.W.n+1)):={j|vertex C v j∈Old}
theorem vertex_castSucc(i:Fin C.W.n):vertex C v i.castSucc=C.W.src i:=by
  simp [vertex,i.isLt,show (⟨i.val,i.isLt⟩:Fin C.W.n)=i from rfl]
theorem vertex_last:vertex C v (Fin.last C.W.n)=v:=by simp [vertex]
theorem older_zero(h0:C.W.src ⟨0,C.W.pos⟩∈Old):0∈older C v Old:=by
  change vertex C v (0:Fin (C.W.n+1))∈Old
  simpa [vertex,C.W.pos] using h0
theorem older_last(hV:v∈Old):Fin.last C.W.n∈older C v Old:=by simpa [older,vertex_last] using hV
theorem vertex_succ (hEnd:C.W.tgt (lastIdx C)=some v)(j:Fin C.W.n):
    C.W.tgt j=some (vertex C v j.succ):=by
  by_cases h:j.val+1<C.W.n
  · have hJ:(j.succ:Fin (C.W.n+1)).val<C.W.n:=h
    rw [vertex,dif_pos hJ]
    exact C.W.chain j ⟨j.val+1,h⟩ rfl
  · have hEq:j=lastIdx C:=Fin.ext (by change j.val=C.W.n-1;have:=j.isLt;omega)
    rw [hEq,hEnd]
    congr 1
    rw [vertex,dif_neg (by simp [lastIdx];have:=C.W.pos;omega)]

variable (h0:C.W.src ⟨0,C.W.pos⟩∈Old)(hV:v∈Old)
variable (hA:∀j,Ar.isle j=endBoundary U K j)
variable (D:PhysicalHoles U K)
variable {P:Option (Fin q)→ℂ→ℂ}{h:Option (Fin q)→ℝ}
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable (hg:ContinuousOn g (Ioo (0:ℝ) 1))
variable (hEnd:C.W.tgt (lastIdx C)=some v)
variable (hDisk:∀u:Fin q,u∉Old→∃E:ℂ≃ₜℂ,E ''closedBall 0 1=K u)
local notation "V₀"=>older C v Old
local notation "k₀"=>fun j=>first V₀ C.W.pos (older_zero C v Old h0) (older_last C v Old hV) j
local notation "k₁"=>fun j=>last V₀ C.W.pos (older_zero C v Old h0) (older_last C v Old hV) j

include hA D H Ex hg hEnd hDisk in
theorem actual_all_old_blocks(j:Fin (count V₀)):
    ∃γ:C(I₀,ℂ),(∀u:I₀,γ u=g (C.W.left (k₀ j)+(u:ℝ)*(C.W.right (k₁ j)-C.W.left (k₀ j))))∧
      Proper (coarseDomain U K Old)ᶜ γ∧C.W.src (k₀ j)∈Old∧vertex C v (k₁ j).succ∈Old∧
      C.W.tgt (k₁ j)=some (vertex C v (k₁ j).succ)∧
      ∃b:C(I₀,ℂ),Conc (⋃u∈Oldᶜ,K u)
        ((List.range' (k₀ j).val ((k₁ j).val-(k₀ j).val+1)).map
          (fun w=>(C.W.seg ⟨min w (C.W.n-1),by have:=C.W.pos;omega⟩).γ)) b∧
        Hom (coarseDomain U K Old)ᶜ b γ:=by
  let a:=k₀ j
  let b:=k₁ j
  have hab:a≤b:=first_last V₀ C.W.pos (older_zero C v Old h0) (older_last C v Old hV) j
  have hY:∀l:Fin C.W.n,a<l→l≤b→C.W.src l∉Old:=by
    intro l hLa hLb hL
    have hNo:=internal_young V₀ C.W.pos (older_zero C v Old h0) (older_last C v Old hV) j l hLa hLb
    apply hNo
    change vertex C v l.castSucc∈Old
    rwa [vertex_castSucc]
  have hStart:C.W.src a∈Old:=by
    have hh:=first_old V₀ C.W.pos (older_zero C v Old h0) (older_last C v Old hV) j
    change vertex C v a.castSucc∈Old at hh
    rwa [vertex_castSucc] at hh
  have hFinish:vertex C v b.succ∈Old:=last_old V₀ C.W.pos (older_zero C v Old h0) (older_last C v Old hV) j
  have hT:C.W.tgt b=some (vertex C v b.succ):=vertex_succ C v hEnd b
  obtain ⟨γ,hEq,hγ0,hγ1,hγ,hPr⟩:=actual_coarse_block_path hA C Old D.sub D.disj hg a b hab hY hStart hFinish hT
  have hγPr:Proper (coarseDomain U K Old)ᶜ γ:=⟨
    fun hz=>hz.2 (mem_iUnion.2 ⟨_,mem_iUnion.2 ⟨hStart,hγ0⟩⟩),
    fun hz=>hz.2 (mem_iUnion.2 ⟨_,mem_iUnion.2 ⟨hFinish,hγ1⟩⟩),
    fun u hu0 hu1 h=>h (hγ u hu0 hu1)⟩
  let m:=b.val-a.val+1
  have hm:0<m:=by omega
  let ix:Fin m→Fin C.W.n:=fun u=>⟨a.val+u.val,by
    have hu:u.val<m:=u.isLt
    have h:=b.isLt
    change a.val≤b.val at hab
    dsimp [m] at hu
    omega⟩
  have hIdxRange (u : Fin m) : (a ≤ ix u) ∧ (ix u ≤ ix u) ∧ (ix u ≤ b) := by
    have hu:=u.isLt
    change u.val<b.val-a.val+1 at hu
    change a.val≤b.val at hab
    change a.val≤a.val+u.val∧a.val+u.val≤a.val+u.val∧a.val+u.val≤b.val
    omega
  have hF:ix ⟨0,hm⟩=a:=Fin.ext (by simp [ix])
  have hL:ix ⟨m-1,by omega⟩=b:=Fin.ext (by change a.val+(m-1)=b.val;dsimp [m];omega)
  have hAdj(u u':Fin m)(h:u.val+1=u'.val):(ix u).val+1=(ix u').val:=by dsimp [ix];omega
  have hYoung(u:Fin m)(hu:0<u.val):C.W.src (ix u)∈(Set.univ:Set (Fin q))\Old:=
    ⟨mem_univ _,hY _ (show a.val<a.val+u.val by omega) (hIdxRange u).2.2⟩
  have hPath(u:Fin m):Proper (coarseDomain U K univ)ᶜ (C.W.seg (ix u)).γ:=by
    let s:=C.W.seg (ix u)
    have he:coarseDomain U K univ=physicalDomain U K:=by ext z;simp [coarseDomain,physicalDomain]
    rw [he]
    exact ⟨endBoundary_outside (some _) s.start,endBoundary_outside _ s.finish,
      fun y h0 h1 hn=>hn (s.inner y h0 h1)⟩
  obtain ⟨w,hw,hHom⟩:=actual_partitioned_block_conc_young hA D H Ex C hg Old univ hDisk
    hab γ hEq hγPr hm ix ix (fun u=>(C.W.seg (ix u)).γ) hIdxRange hF hL hAdj hYoung
    (fun u=>(C.W.seg (ix u)).eq) hPath
  have hList:List.ofFn (fun u:Fin m=>(C.W.seg (ix u)).γ)=
        ((List.range' a.val m).map
          (fun w=>(C.W.seg ⟨min w (C.W.n-1),by have:=C.W.pos;omega⟩).γ)):=by
    apply List.ext_getElem
    · simp [m]
    · intro u hu hu'
      have hu0 : u < m := by simpa only [List.length_ofFn] using hu
      have hr : u < (List.range' a.val m).length := by
        simpa only [List.length_range'] using hu0
      have hRange : (List.range' a.val m)[u]'hr = a.val + u := by
        exact (List.getElem_range' hr).trans (by rw [one_mul])
      simp only [List.getElem_ofFn,List.getElem_map]
      apply congrArg (fun i : Fin C.W.n => (C.W.seg i).γ)
      apply Fin.ext
      change a.val+u=min ((List.range' a.val m)[u]'hr) (C.W.n-1)
      rw [hRange]
      have h := (ix ⟨u,hu0⟩).isLt
      change a.val+u<C.W.n at h
      omega
  have hDiff : (Set.univ : Set (Fin q)) \ Old = Oldᶜ := by
    ext z
    change (z ∈ (Set.univ : Set (Fin q)) ∧ z ∉ Old) ↔ z ∉ Old
    exact ⟨And.right,fun hz=>⟨mem_univ _,hz⟩⟩
  rw [hList,hDiff] at hw
  exact ⟨γ,hEq,hγPr,hStart,hFinish,hT,w,hw,hHom⟩
end GeneralMultibrot.ActualPrimitiveAllRawBlocks
