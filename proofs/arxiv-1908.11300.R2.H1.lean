import OMAReductions.R_arxiv_1908_11300_R2
import Mathlib
namespace HertzPicouleau
open Classical
private abbrev _IJ {α β:Sort _}:=@Function.Injective α β
private abbrev _A (a b:Bool):=Bool.and_eq_true a b
private abbrev _O (a b:Bool):=Bool.or_eq_true a b
private abbrev _F:=Bool.false_eq_true
private abbrev _N:=Bool.not_true
private abbrev _D {p:Prop} [inst:Decidable p]:=@decide_eq_true_eq p inst
private abbrev _U {p:Prop} [inst:Decidable p]:=@of_decide_eq_true p inst
private abbrev _G {α} {l:List α} {n:Nat} {i:Fin n} {h:i.1 < l.length}:=Fin.getElem_fin (a:=l) (i:=i) (h:=h)
private abbrev _LA {α} {as bs:List α}:=@List.length_append α as bs
private abbrev _LR {α} {n:Nat} {a:α}:=@List.length_replicate α n a
private abbrev _LS {α} {a:α}:=@List.length_singleton α a
private abbrev _GR {α} {l₁ l₂:List α} {i:Nat} (h:l₁.length ≤ i) {h':i < (l₁++l₂).length}:=@List.getElem_append_right α l₁ l₂ i h h'
private abbrev _GL {α} {l₁ l₂:List α} {i:Nat} (h:i < l₁.length) {h':i < (l₁++l₂).length}:=@List.getElem_append_left α i l₁ l₂ h h'
private abbrev _GE {α} {a:α} {n i:Nat} {h:i < (List.replicate n a).length}:=@List.getElem_replicate α a n i h
private abbrev _GZ {α} {a:α} {l:List α} {h:0 < (a::l).length}:=@List.getElem_cons_zero α a l h
private abbrev _MM {α β} {f:α → β} {b:β} {l:List α}:=@List.mem_map α β b f l
private abbrev _MR {m n:Nat}:=@List.mem_range m n
private abbrev _AA {α} (l₁ l₂ l₃:List α):=List.append_assoc l₁ l₂ l₃
private abbrev _AL {α} {l:List α} {p:α → Bool}:=@List.all_eq_true α p l
private abbrev _DZ {a b:Int}:=@Int.dvd_of_emod_eq_zero a b
private abbrev _TN {a:Int}:=@Int.toNat_of_nonneg a
private abbrev _SC (n m:Nat):=Nat.add_sub_cancel_left n m
private abbrev _GM {α} {l:List α} {n:Nat} (h:n < l.length):=@List.getElem_mem α l n h
private abbrev _SA {α} [Add α] [Zero α] [Std.Associative (α:=α) (·+·)] [Std.LawfulIdentity (α:=α) (·+·) 0] {l₁ l₂:List α}:=@List.sum_append α _ _ _ _ l₁ l₂
private abbrev _SR {α} [AddMonoid α] {n:Nat} {a:α}:=@List.sum_replicate α _ n a
private abbrev _MN {α} {a:α}:=@List.not_mem_nil α a
private abbrev _BE {α} [BEq α] [LawfulBEq α] {a b:α}:=@beq_iff_eq α _ _ a b
private abbrev _BS {α} [BEq α] [ReflBEq α] {a:α}:=@beq_self_eq_true α _ _ a
private abbrev _IN {c:Prop} [inst:Decidable c] {α} {a b:α} (h:¬c):=@if_neg c inst h α a b
private abbrev _IP {c:Prop} [inst:Decidable c] {α} {a b:α} (h:c):=@if_pos c inst h α a b
private abbrev _DN {c:Prop} [inst:Decidable c] {α} {t:c → α} {e:¬c → α} (h:¬c):=@dif_neg c inst h α t e
private abbrev _DP {c:Prop} [inst:Decidable c] {α} {t:c → α} {e:¬c → α} (h:c):=@dif_pos c inst h α t e
private abbrev _CA {α β} {a₁ a₂:α} (f:α → β) (h:a₁=a₂):=@congrArg α β a₁ a₂ f h
open OMA.S_arxiv_1908_11300
lemma _d0 (b:List ℕ) :
  Fintype.card (Vert b)=b.sum:=by
 simp[Vert,Fintype.card_sigma,Fin.sum_univ_def]
def _CG (b:List ℕ):Prop :=
 ∃ f:Vert b ≃ Fin b.sum,
  _IJ fun v=>((f (next v):ℕ):ℤ)-(f v:ℕ)
lemma _c1 (e:List ℕ):_CG e ↔ HasGDL e:=by
 have g:Fintype.card (Vert e)=e.sum:=_d0 e;constructor
 . rintro ⟨f,hf⟩
   refine ⟨f.trans (finCongr g.symm),?_⟩;intro d b h;apply hf;simpa[finCongr] using h
 . rintro ⟨f,hf⟩
   refine ⟨f.trans (finCongr g),?_⟩;intro d b h;apply hf;simpa[finCongr] using h
lemma _j2 {o n:List ℕ} (z:o.Perm n) :
  ∃ e:Vert o ≃ Vert n,∀ v,e (next v)=next (e v):=by
 induction z with
 | nil=>exact ⟨Equiv.refl _,fun _=>rfl⟩
 | @cons x l₁ l₂ _ ih =>
  rcases ih with ⟨e,w⟩
  let d:Vert (x::l₁)->Vert (x::l₂):=fun ⟨i,j⟩ =>
    Fin.cases (motive:=fun i=>Fin (x::l₁)[i]->Vert (x::l₂))
     (fun j=>⟨⟨0,by simp⟩,j⟩)
     (fun i' j=>let p:=e ⟨i',j⟩;⟨p.1.succ,p.2⟩) i j
  let f:Vert (x::l₂)->Vert (x::l₁):=fun ⟨i,j⟩ =>
    Fin.cases (motive:=fun i=>Fin (x::l₂)[i]->Vert (x::l₁))
     (fun j=>⟨⟨0,by simp⟩,j⟩)
     (fun i' j=>let p:=e.symm ⟨i',j⟩;⟨p.1.succ,p.2⟩) i j
  refine ⟨{
    toFun:=d
    invFun:=f
    left_inv:=by
     rintro ⟨i,j⟩
     refine Fin.cases (motive:=fun i=>∀ j,f (d ⟨i,j⟩)=⟨i,j⟩) ?_ ?_ i j
     . intro j;rfl
     . intro i' j;simp only[d,f,Fin.cases_succ];have s:(⟨(e ⟨i',j⟩).1,(e ⟨i',j⟩).2⟩:Vert l₂)=e ⟨i',j⟩:=rfl;rw[s,Equiv.symm_apply_apply]
    right_inv:=by
     rintro ⟨i,j⟩
     refine Fin.cases (motive:=fun i=>∀ j,d (f ⟨i,j⟩)=⟨i,j⟩) ?_ ?_ i j
     . intro j;rfl
     . intro i' j;simp only[d,f,Fin.cases_succ];have s:(⟨(e.symm ⟨i',j⟩).1,(e.symm ⟨i',j⟩).2⟩:Vert l₁)=e.symm ⟨i',j⟩:=rfl;rw[s,Equiv.apply_symm_apply]
  },?_⟩
  rintro ⟨i,j⟩
  refine Fin.cases (motive:=fun i=>∀ j,d (next ⟨i,j⟩)=next (d ⟨i,j⟩)) ?_ ?_ i j
  . intro j;rfl
  . intro i' j;have s:=w ⟨i',j⟩;simp only[d,next,Fin.cases_succ] at s ⊢;exact _CA (fun p:Vert l₂=>(⟨p.1.succ,p.2⟩:Vert (x::l₂))) s
 | @swap x y l =>
  let d:Vert (y::x::l)->Vert (x::y::l):=fun ⟨i,j⟩ =>
    Fin.cases (motive:=fun i=>Fin (y::x::l)[i]->Vert (x::y::l))
     (fun j=>⟨⟨1,by simp⟩,j⟩)
     (fun b=>Fin.cases (motive:=fun b=>Fin (y::x::l)[b.succ]->Vert (x::y::l))
       (fun j=>⟨⟨0,by simp⟩,j⟩)
       (fun g j=>⟨g.succ.succ,j⟩) b) i j
  let f:Vert (x::y::l)->Vert (y::x::l):=fun ⟨i,j⟩ =>
    Fin.cases (motive:=fun i=>Fin (x::y::l)[i]->Vert (y::x::l))
     (fun j=>⟨⟨1,by simp⟩,j⟩)
     (fun b=>Fin.cases (motive:=fun b=>Fin (x::y::l)[b.succ]->Vert (y::x::l))
       (fun j=>⟨⟨0,by simp⟩,j⟩)
       (fun g j=>⟨g.succ.succ,j⟩) b) i j
  refine ⟨{
    toFun:=d
    invFun:=f
    left_inv:=by
     rintro ⟨i,j⟩
     refine Fin.cases (motive:=fun i=>∀ j,f (d ⟨i,j⟩)=⟨i,j⟩)
       (fun _=>rfl)
       (fun b=>Fin.cases (motive:=fun b=>∀ j,f (d ⟨b.succ,j⟩)=⟨b.succ,j⟩)
        (fun _=>rfl) (fun _ _=>rfl) b) i j
    right_inv:=by
     rintro ⟨i,j⟩
     refine Fin.cases (motive:=fun i=>∀ j,d (f ⟨i,j⟩)=⟨i,j⟩)
       (fun _=>rfl)
       (fun b=>Fin.cases (motive:=fun b=>∀ j,d (f ⟨b.succ,j⟩)=⟨b.succ,j⟩)
        (fun _=>rfl) (fun _ _=>rfl) b) i j
  },?_⟩
  rintro ⟨i,j⟩
  refine Fin.cases (motive:=fun i=>∀ j,d (next ⟨i,j⟩)=next (d ⟨i,j⟩))
    (fun _=>rfl)
    (fun b=>Fin.cases (motive:=fun b=>∀ j,d (next ⟨b.succ,j⟩)=next (d ⟨b.succ,j⟩))
     (fun _=>rfl) (fun _ _=>rfl) b) i j
 | trans _ _ ih₁ ih₂ =>
  rcases ih₁ with ⟨t,q⟩;rcases ih₂ with ⟨u,r⟩;exact ⟨t.trans u,fun v=>by simp[q,r]⟩
lemma _a9 {d b:List ℕ} (o:d.Perm b) :
  _CG d->_CG b:=by
 rintro ⟨f,hf⟩
 rcases _j2 o with ⟨e,q⟩;have hs:d.sum=b.sum:=o.sum_eq;refine ⟨e.symm.trans (f.trans (finCongr hs)),?_⟩;intro g l h
 have r:∀ v,e.symm (next v)=next (e.symm v):=by
  intro v;apply e.injective;simp[q]
 have n:((f (next (e.symm g)):ℕ):ℤ)-(f (e.symm g):ℕ) =
   ((f (next (e.symm l)):ℕ):ℤ)-(f (e.symm l):ℕ):=by
  simpa[r,finCongr] using h
 exact e.symm.injective (hf n)
def _SU (d b:List ℕ):Prop :=
 ∃ (h2:∀ i:Fin b.length,2<=b[i])
  (f:Vert (d++b) ≃ Fin (d++b).sum),
  _IJ (fun v=>((f (next v):ℕ):ℤ)-(f v:ℕ)) ∧
  ∀ i:Fin b.length,
   let e:Fin (d++b).length:=⟨d.length+i.1,by simp⟩
   have hgt:2<=(d++b)[e]:=by
    simpa[e,_GR] using h2 i
   (f ⟨e,⟨0,by omega⟩⟩:ℕ)=i.1 ∧
   (f ⟨e,⟨1,by omega⟩⟩:ℕ)=(d++b).sum-2 - i.1
def _l3 (d b:List ℕ):Prop :=
 ∃ (h2:∀ i:Fin b.length,2<=b[i])
  (f:Vert (d++b) ≃ Fin (d++b).sum),
  _IJ (fun v=>((f (next v):ℕ):ℤ)-(f v:ℕ)) ∧
  ∀ i:Fin b.length,
   let e:Fin (d++b).length:=⟨d.length+i.1,by simp⟩
   have hgt:2<=(d++b)[e]:=by
    simpa[e,_GR] using h2 i
   (f ⟨e,⟨0,by omega⟩⟩:ℕ)=i.1+1 ∧
   (f ⟨e,⟨1,by omega⟩⟩:ℕ)=(d++b).sum-1 - i.1
def _f5 (n:ℕ) (hn:2<=n) (j:Fin n):Fin n :=
 if h0:j.1=0 then ⟨1,by omega⟩
 else if h1:j.1=1 then ⟨0,by omega⟩
 else ⟨n+1-j.1,by omega⟩
lemma _e7 (n:ℕ) (f:2<=n) (j:Fin n) :
   _f5 n f (_f5 n f j)=j:=by
 ext;unfold _f5
 by_cases e:j.1=0
 . simp[e]
 . by_cases g:j.1=1
   . simp[g]
   . have hj:2<=j.1:=(by omega);have hlt:=j.2;have b:n+1-j.1≠0:=(by omega);have d:n+1-j.1≠1:=(by omega);simp[e,g,b,d];omega
lemma _j (n:ℕ) (x:Fin n) :
   (finRotate n x:ℕ)=if x.1+1 < n then x.1+1 else 0:=by
 rcases n with _ | m
 . exact Fin.elim0 x
 . by_cases h:x.1+1 < m+1
   . rw[_IP h];simp only[finRotate_apply,Fin.val_add,Fin.val_one'];rcases m with _ | m'
     . omega
     . rw[Nat.mod_eq_of_lt (by omega:1 < m'+2),Nat.mod_eq_of_lt h]
   . rw[_IN h];have b:x=Fin.last m:=(by ext;simp[Fin.last];omega);subst b;simp[finRotate_apply]
lemma _i4 (n:ℕ) (o:2<=n) (j:Fin n) :
   finRotate n (_f5 n o (finRotate n j))=_f5 n o j:=by
 have hjlt:j.1 < n:=j.2
 have g:∀ x:Fin n,(_f5 n o x:ℕ) =
     if x.1=0 then 1 else if x.1=1 then 0 else n+1-x.1:=by
   intro x;unfold _f5;split_ifs<;>rfl
 ext;rw[_j,g (finRotate n j),g j]
 by_cases d:j.1=0
 . have f:(finRotate n j).1=1:=(by rw[_j];simp[d,show 1 < n by omega])
   have e:(if (finRotate n j).1=0 then 1 else if (finRotate n j).1=1 then 0 else n+1-(finRotate n j).1)=0:=by
     rw[f];simp
   rw[e];simp[d,show 1 < n by omega]
 . by_cases hlast:j.1+1=n
   . have f:(finRotate n j).1=0:=(by rw[_j];simp[show ¬ j.1+1 < n by omega])
     have e:(if (finRotate n j).1=0 then 1 else if (finRotate n j).1=1 then 0 else n+1-(finRotate n j).1)=1:=by
       rw[f];simp
     rw[e]
     by_cases l:n=2
     . have b:j.1=1:=(by omega);simp[b,l]
     . have b:j.1≠1:=(by omega);simp[d,b,show 2 < n by omega];omega
   . by_cases b:j.1=1
     . have f:(finRotate n j).1=2:=(by rw[_j];simp[b,show 2 < n by omega])
       have e:(if (finRotate n j).1=0 then 1 else if (finRotate n j).1=1 then 0 else n+1-(finRotate n j).1)=n-1:=by
        rw[f];simp
       rw[e];simp[b,show ¬ (n-1+1 < n) by omega]
     . have f:(finRotate n j).1=j.1+1:=(by rw[_j];simp[show j.1+1 < n by omega])
       have e:(if (finRotate n j).1=0 then 1 else if (finRotate n j).1=1 then 0 else n+1-(finRotate n j).1)=n-j.1:=by
        rw[f];simp;omega
       rw[e];simp[d,b,show n-j.1+1 < n by omega];omega
lemma _i3 {b d:List ℕ}
   (v3:∀ L ∈ b,2<=L) (hd:_l3 b d) :
   _SU b d:=by
 rcases hd with ⟨h2,f,o,y⟩
 have e:∀ c:Fin (b++d).length,2<=(b++d)[c]:=by
   intro c
   by_cases hc:c.1 < b.length
   . have l:(b++d)[c]=b[c.1]:=_GL hc;rw[l];exact v3 _ (_GM _)
   . have v0:c.1-b.length < d.length:=(by have:=c.2;simp at this;omega)
     have l:(b++d)[c]=d[c.1-b.length] :=
      _GR (by omega)
     rw[l];exact h2 ⟨c.1-b.length,v0⟩
 let M:=(b++d).sum
 let n:Vert (b++d) ≃ Vert (b++d):={
   toFun:=fun ⟨c,j⟩=>⟨c,_f5 _ (e c) j⟩
   invFun:=fun ⟨c,j⟩=>⟨c,_f5 _ (e c) j⟩
   left_inv:=fun ⟨c,j⟩=>by simp[_e7]
   right_inv:=fun ⟨c,j⟩=>by simp[_e7]
 }
 let z:Fin M ≃ Fin M:={
   toFun:=fun x=>⟨M-1 - x.1,by omega⟩
   invFun:=fun x=>⟨M-1 - x.1,by omega⟩
   left_inv:=fun x=>by ext;dsimp;omega
   right_inv:=fun x=>by ext;dsimp;omega
 }
 let f':Vert (b++d) ≃ Fin M:=n.trans (f.trans z);refine ⟨h2,f',?_,?_⟩
 . intro q r g;dsimp only at g
   have u:∀ v:Vert (b++d),
      ((f' (next v):ℕ):ℤ)-(f' v:ℕ) =
      ((f (next (n (next v))):ℕ):ℤ)-(f (n (next v)):ℕ):=by
     rintro ⟨c,j⟩
     have s:next (n (next ⟨c,j⟩))=n ⟨c,j⟩:=by
      simp only[next,n,Equiv.coe_fn_mk];exact _CA (Sigma.mk c) (_i4 _ (e c) j)
     rw[s];simp only[f',z,Equiv.trans_apply,Equiv.coe_fn_mk];have b1:=(f (n ⟨c,j⟩)).2;have b2:=(f (n (next ⟨c,j⟩))).2;omega
   rw[u q,u r] at g;have h1:=n.injective (o g);rcases q with ⟨w,j₁⟩;rcases r with ⟨c₂,j₂⟩;simp only[next,Sigma.mk.inj_iff] at h1;rcases h1 with ⟨rfl,hj⟩;rw[heq_eq_eq] at hj;exact _CA (Sigma.mk w) ((finRotate _).injective hj)
 . intro i;let t:Fin (b++d).length:=⟨b.length+i.1,by simp⟩
   have hgt:2<=(b++d)[t]:=by
     simpa[t,_GR] using h2 i
   rcases y i with ⟨v1,v2⟩
   have hi_lt:i.1+1 < M:=by
     have:=(f ⟨t,⟨0,by omega⟩⟩).2
     omega
   constructor
   . simp only[f',n,z,Equiv.trans_apply,Equiv.coe_fn_mk,_f5,dite_true];rw[v2];omega
   . simp only[f',n,z,Equiv.trans_apply,Equiv.coe_fn_mk,_f5];simp only[Nat.one_ne_zero,dite_false,dite_true];rw[v1];omega
def _x (M first cur:ℕ) (e:List ℕ) (d f:ℕ):Option (ℕ × ℕ) :=
 if cur>=M||d.testBit cur then none
 else
  let d':=d|||(1<<<cur)
  match e with
  | [] =>
   let b:=first+M-cur
   if f.testBit b then none else some (d',f|||(1<<<b))
  | nxt::tl =>
   let b:=nxt+M-cur
   if f.testBit b then none
   else _x M first nxt tl d' (f|||(1<<<b))
def _a5 (M:ℕ) (e:List (List ℕ)) (d b:ℕ):Bool :=
 match e with
 | []=>true
 | []::_=>false
 | (h::t)::rest =>
  match _x M h h t d b with
  | none=>false
  | some (d',b')=>_a5 M rest d' b'
def _a0 (M:ℕ) (b:List (List ℕ)):Bool :=
 (b.map List.length).sum==M&&_a5 M b 0 0
def _j0 (M k:ℕ) (e:List (List ℕ)):Bool :=
 let d:=e.drop (e.length-k)
 k<=e.length &&
 (List.range k).all fun i =>
  match d[i]? with
  | some (a::b::_)=>a==i&&b==M-2 - i
  | _=>false
def verifyTableUBool (M k:ℕ) (b:List (List ℕ)):Bool :=
 _a0 M b&&_j0 M k b
lemma _c (m a b:ℕ) :
   (m|||(1<<<a)).testBit b=(m.testBit b||decide (a=b)):=by
 rw[Nat.testBit_lor,Nat.testBit_shiftLeft]
 by_cases h:a=b
 . subst h;simp
 . by_cases d:a<=b
   . have f:b-a≠0:=(by omega)
     have e:Nat.testBit 1 (b-a)=false:=by
      cases h1:Nat.testBit 1 (b-a)
      . rfl
      . exfalso;exact f (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h1)
     simp[h,d,e]
   . simp[h,d]
def cycleArcPairs:List ℕ->List (ℕ × ℕ)
 | []=>[]
 | h::t=>go h h t
where
 go (first cur:ℕ):List ℕ->List (ℕ × ℕ)
  | []=>[(cur,first)]
  | nxt::tl=>(cur,nxt)::go first nxt tl
lemma _g3 (M first cur:ℕ) (l:List ℕ) (o q o' q':ℕ)
  (g:_x M first cur l o q=some (o',q')) :
  (∀ b,o.testBit b=true->o'.testBit b=true) ∧
  (∀ b,q.testBit b=true->q'.testBit b=true) ∧
  (∀ p ∈ cycleArcPairs.go first cur l,
    p.1 < M∧o.testBit p.1=false∧o'.testBit p.1=true ∧
    q.testBit (p.2+M-p.1)=false∧q'.testBit (p.2+M-p.1)=true) ∧
  ((cycleArcPairs.go first cur l).map Prod.fst).Nodup ∧
  ((cycleArcPairs.go first cur l).map (fun p=>p.2+M-p.1)).Nodup:=by
 induction l generalizing cur o q with
 | nil =>
  unfold _x at g;simp only[_O,_D] at g;split_ifs at g with h1 h2;simp only[Option.some.injEq,Prod.mk.injEq] at g;rcases g with ⟨rfl,rfl⟩;push Not at h1;have y:cur < M:=(by omega)
  have w:o.testBit cur=false:=by cases h:o.testBit cur<;>simp_all
  have z:q.testBit (first+M-cur)=false:=by
    cases h:q.testBit (first+M-cur)<;>simp_all
  refine ⟨?_,?_,?_,?_,?_⟩
  . intro b v;rw[_c,v];rfl
  . intro b v;rw[_c,v];rfl
  . intro p s;simp only[cycleArcPairs.go,List.mem_singleton] at s;subst s;refine ⟨y,w,?_,z,?_⟩
    . rw[_c];simp
    . rw[_c];simp
  . simp[cycleArcPairs.go]
  . simp[cycleArcPairs.go]
 | cons nxt tl ih =>
  unfold _x at g;simp only[_O,_D] at g;split_ifs at g with h1 h2;push Not at h1;have y:cur < M:=(by omega)
  have w:o.testBit cur=false:=by cases h:o.testBit cur<;>simp_all
  have z:q.testBit (nxt+M-cur)=false:=by
    cases h:q.testBit (nxt+M-cur)<;>simp_all
  rcases ih nxt (o|||(1<<<cur)) (q|||(1<<<(nxt+M-cur))) g with
    ⟨d,f,r,x,v0⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  . intro b v;apply d;rw[_c,v];rfl
  . intro b v;apply f;rw[_c,v];rfl
  . intro p s;simp only[cycleArcPairs.go,List.mem_cons] at s;rcases s with rfl | s
    . refine ⟨y,w,d _ (by rw[_c];simp),
        z,f _ (by rw[_c];simp)⟩
    . rcases r p s with ⟨v4,u,v2,t,v1⟩;refine ⟨v4,?_,v2,?_,v1⟩
      . rw[_c] at u;simpa using (Bool.or_eq_false_iff.mp u).1
      . rw[_c] at t;simpa using (Bool.or_eq_false_iff.mp t).1
  . simp only[cycleArcPairs.go,List.map_cons,List.nodup_cons];refine ⟨?_,x⟩;intro e;rw[_MM] at e;rcases e with ⟨p,s,rfl⟩
    have:=(r p s).2.1
    rw[_c] at this;simp at this
  . simp only[cycleArcPairs.go,List.map_cons,List.nodup_cons];refine ⟨?_,v0⟩;intro n;rw[_MM] at n;rcases n with ⟨p,s,v3⟩
    have:=(r p s).2.2.2.1
    rw[v3,_c] at this;simp at this
lemma _g1 (M:ℕ) (cs:List (List ℕ)) (n q:ℕ)
  (f:_a5 M cs n q=true) :
  (∀ c ∈ cs,c≠[]) ∧
  (∀ p ∈ cs.flatMap cycleArcPairs,p.1 < M∧n.testBit p.1=false∧q.testBit (p.2+M-p.1)=false) ∧
  ((cs.flatMap cycleArcPairs).map Prod.fst).Nodup ∧
  ((cs.flatMap cycleArcPairs).map (fun p=>p.2+M-p.1)).Nodup:=by
 induction cs generalizing n q with
 | nil=>simp
 | cons c rest ih =>
  cases c with
  | nil=>simp[_a5] at f
  | cons h t =>
   simp only[_a5] at f
   cases hca:_x M h h t n q with
   | none=>simp[hca] at f
   | some vd =>
    rcases vd with ⟨n',q'⟩;simp only[hca] at f
    rcases _g3 M h h t n q n' q' hca with
      ⟨z,r,d,u,v0⟩
    rcases ih n' q' f with ⟨v4,b,s,v2⟩;refine ⟨?_,?_,?_,?_⟩
    . intro x hx;rcases List.mem_cons.mp hx with rfl | hx
      . exact List.cons_ne_nil _ _
      . exact v4 x hx
    . intro p hp;simp only[List.flatMap_cons,List.mem_append,cycleArcPairs] at hp;rcases hp with hp | hp
      . rcases d p hp with ⟨v,o,_,h4,_⟩;exact ⟨v,o,h4⟩
      . rcases b p hp with ⟨v,o,h3⟩;refine ⟨v,?_,?_⟩
        . cases hv:n.testBit p.1
          . rfl
          . exact absurd (z _ hv) (by simp[o])
        . cases hd:q.testBit (p.2+M-p.1)
          . rfl
          . exact absurd (r _ hd) (by simp[h3])
    . simp only[List.flatMap_cons,List.map_append,List.nodup_append,cycleArcPairs];refine ⟨u,s,?_⟩;intro x l y g w;subst w;rw[_MM] at l g;rcases l with ⟨p1,v1,rfl⟩;rcases g with ⟨p2,v3,e⟩;have v:=(d p1 v1).2.2.1;have o:=(b p2 v3).2.1;rw[e] at o;simp[v] at o
    . simp only[List.flatMap_cons,List.map_append,List.nodup_append,cycleArcPairs];refine ⟨v0,v2,?_⟩;intro x l y g w;subst w;rw[_MM] at l g;rcases l with ⟨p1,v1,rfl⟩;rcases g with ⟨p2,v3,e⟩;have v:=(d p1 v1).2.2.2.2;have o:=(b p2 v3).2.2;rw[e] at o;simp[v] at o
lemma _b5 (first d:ℕ) (b:List ℕ) :
  (cycleArcPairs.go first d b).length=b.length+1:=by
 induction b generalizing d with
 | nil=>rfl
 | cons nxt tl ih=>simp[cycleArcPairs.go,ih]
lemma _o (c:List ℕ) :
  (cycleArcPairs c).length=c.length:=by
 cases c with
 | nil=>rfl
 | cons h t=>simp[cycleArcPairs,_b5]
lemma _e5 (first e:ℕ) (b:List ℕ) (j:ℕ) (f:j < b.length+1) :
  (cycleArcPairs.go first e b)[j]'(by rw[_b5];exact f) =
  ((e::b)[j]'(by simpa using f),
   if hlt:j+1 < b.length+1 then (e::b)[j+1]'(by simpa using hlt) else first):=by
 induction b generalizing e j with
 | nil =>
  have g:j=0:=(by simp at f;omega);subst g;simp[cycleArcPairs.go]
 | cons nxt tl ih =>
  cases j with
  | zero=>simp[cycleArcPairs.go]
  | succ j' =>
    have f':j' < tl.length+1:=(by simp at f;omega);simp only[cycleArcPairs.go,List.getElem_cons_succ];rw[ih nxt j' f']
    by_cases hlt:j'+1 < tl.length+1
    . have d:j'+1+1 < (nxt::tl).length+1:=(by simp;omega);rw[_DP hlt,_DP d]
      rfl
    . have d:¬ (j'+1+1 < (nxt::tl).length+1):=(by simp;omega);rw[_DN hlt,_DN d]
lemma _g0 (b:List ℕ) (j:ℕ) (f:j < b.length) :
  (cycleArcPairs b)[j]'(by rw[_o];exact f) =
  (b[j],b[(j+1)%b.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt f))):=by
 cases b with
 | nil=>simp at f
 | cons h t =>
  simp only[cycleArcPairs];rw[_e5 h h t j (by simpa using f)];congr 1
  by_cases e:j+1 < t.length+1
  . have d:(j+1)%(t.length+1)=j+1:=Nat.mod_eq_of_lt e;simp[e,d]
  . have g:j+1=t.length+1:=(by simp at f ⊢;omega);have d:(j+1)%(t.length+1)=0:=(by rw[g,Nat.mod_self]);simp[e,d]
lemma _f3 (M:ℕ) (e:List (List ℕ))
  (w3:_a0 M e=true) :
  ∃ (_hsum:(e.map List.length).sum=M)
    (f:Vert (e.map List.length) ≃ Fin (e.map List.length).sum),
    _IJ (fun v=>((f (next v):ℕ):ℤ)-(f v:ℕ)) ∧
    ∀ v:Vert (e.map List.length),
      (f v:ℕ)=(e[v.1.1]'(by simpa using v.1.2))[v.2.1]'(by simpa using v.2.2):=by
 unfold _a0 at w3;rw[_A,_BE] at w3;rcases w3 with ⟨y3,u4⟩;rcases _g1 M e 0 0 u4 with ⟨hne,u7,u9,y4⟩;let l:=e.flatMap cycleArcPairs
 have u2:l.length=(e.map List.length).sum:=by
  simp[l,List.length_flatMap,_o]
 have q:∀ (i:ℕ) (hi:i < e.length) (j:ℕ) (hj:j < e[i].length),
    ∃ (z:ℕ) (w:z < l.length),
      z=((e.take i).map List.length).sum+j ∧
      l[z]'w=(e[i][j],e[i][(j+1)%e[i].length]'(Nat.mod_lt _ (by omega))):=by
  intro i hi j hj
  have v6:e=e.take i++e[i]::e.drop (i+1):=by
    have h1:e.drop i=e[i]::e.drop (i+1):=List.drop_eq_getElem_cons hi;rw[<- h1,List.take_append_drop]
  have v9:((e.take i).map List.length).sum+j < l.length:=by
    rw[u2]
    conv_rhs=>rw[v6]
    simp only[List.map_append,List.map_cons,_SA,List.sum_cons];omega
  refine ⟨((e.take i).map List.length).sum+j,v9,rfl,?_⟩
  have s:((e.take i).flatMap cycleArcPairs).length=((e.take i).map List.length).sum:=by
    simp[List.length_flatMap,_o]
  have w6:l=(e.take i).flatMap cycleArcPairs ++
      (cycleArcPairs e[i]++(e.drop (i+1)).flatMap cycleArcPairs):=by
    dsimp[l]
    conv_lhs=>rw[v6]
    rw[List.flatMap_append,List.flatMap_cons]
  have u1:((e.take i).flatMap cycleArcPairs).length<=((e.take i).map List.length).sum+j:=by
    rw[s];omega
  have w2:((e.take i).map List.length).sum+j-((e.take i).flatMap cycleArcPairs).length=j:=by
    rw[s];omega
  have w7:l[((e.take i).map List.length).sum+j]'v9 =
      (cycleArcPairs e[i]++(e.drop (i+1)).flatMap cycleArcPairs)[j]'(by
       rw[_LA,_o];omega):=by
    simp only[w6];rw[_GR u1];simp only[w2]
  rw[w7,_GL (by rw[_o];exact hj)];exact _g0 e[i] j hj
 have t:∀ n o:Vert (e.map List.length),
    ((e.take n.1.1).map List.length).sum+n.2.1 =
    ((e.take o.1.1).map List.length).sum+o.2.1->n=o:=by
  rintro ⟨⟨i₁,hi₁⟩,⟨j₁,hj₁⟩⟩ ⟨⟨i₂,hi₂⟩,⟨j₂,hj₂⟩⟩ w9
  dsimp only at w9;have hi₁':i₁ < e.length:=(by simpa using hi₁);have hi₂':i₂ < e.length:=(by simpa using hi₂);have hj₁':j₁ < e[i₁].length:=(by simpa using hj₁);have hj₂':j₂ < e[i₂].length:=(by simpa using hj₂)
  have v7:∀ (a b:ℕ) (y8:a < b) (hb:b < e.length),
      ((e.take a).map List.length).sum+(e[a]'(by omega)).length<=((e.take b).map List.length).sum:=by
    intro a b y8 hb;have ha:a < e.length:=(by omega)
    have h1:(e.take b)=e.take a++e[a]'ha::(e.drop (a+1)).take (b-a - 1):=by
      have v3:e.take b=e.take a++(e.drop a).take (b-a):=by
       have w4:b=a+(b-a):=(by omega)
       conv_lhs=>rw[w4,List.take_add]
      rw[v3];congr 1;have w8:e.drop a=e[a]'ha::e.drop (a+1):=List.drop_eq_getElem_cons ha;rw[w8]
      cases hba:b-a with
      | zero=>omega
      | succ d=>rfl
    rw[h1];simp
  by_cases u3:i₁ < i₂
  . have:=v7 i₁ i₂ u3 hi₂';omega
  . by_cases y7:i₂ < i₁
    . have:=v7 i₂ i₁ y7 hi₁';omega
    . have hi:i₁=i₂:=(by omega);subst hi;have hj:j₁=j₂:=(by omega);subst hj;rfl
 have v1:∀ v:Vert (e.map List.length),
    (e[v.1.1]'(by simpa using v.1.2))[v.2.1]'(by simpa using v.2.2) < (e.map List.length).sum:=by
  intro v;rcases q v.1.1 (by simpa using v.1.2) v.2.1 (by simpa using v.2.2) with ⟨z,w,_,u8⟩;have y9:l[z]'w ∈ l:=_GM w;have h1:=(u7 _ y9).1;rw[u8] at h1;omega
 let g:Vert (e.map List.length)->Fin (e.map List.length).sum :=
  fun v=>⟨(e[v.1.1]'(by simpa using v.1.2))[v.2.1]'(by simpa using v.2.2),v1 v⟩
 have w1:_IJ g:=by
  intro n o y6;rcases q n.1.1 (by simpa using n.1.2) n.2.1 (by simpa using n.2.2) with ⟨v0,v2,u0,x⟩;rcases q o.1.1 (by simpa using o.1.2) o.2.1 (by simpa using o.2.2) with ⟨y,v5,w5,u⟩
  have u6:(l.map Prod.fst)[v0]'(by simpa using v2)=(l.map Prod.fst)[y]'(by simpa using v5):=by
    simp only[List.getElem_map,x,u];exact _CA Fin.val y6
  have u5:v0=y:=(List.Nodup.getElem_inj_iff u9).mp u6;exact t n o (by omega)
 have w0:Function.Bijective g :=
  (Fintype.bijective_iff_injective_and_card g).mpr ⟨w1,by rw[_d0,Fintype.card_fin]⟩
 let f:Vert (e.map List.length) ≃ Fin (e.map List.length).sum:=Equiv.ofBijective g w0;refine ⟨y3,f,?_,fun v=>rfl⟩;intro n o v4
 have r:∀ v:Vert (e.map List.length),
    (f (next v):ℕ)=(e[v.1.1]'(by simpa using v.1.2))[(v.2.1+1)%(e[v.1.1]'(by simpa using v.1.2)).length]'(Nat.mod_lt _ (by
      have:=v.2.2;simp at this;omega)):=by
  intro v;simp only[f,Equiv.ofBijective_apply,g,next];have y0:=_j (e.map List.length)[v.1] v.2;congr 1
  by_cases u3:v.2.1+1 < (e[v.1.1]'(by simpa using v.1.2)).length
  . have v8:(v.2.1+1)%(e[v.1.1]'(by simpa using v.1.2)).length=v.2.1+1:=Nat.mod_eq_of_lt u3;rw[y0,v8];split_ifs<;>simp_all
  . have w9:v.2.1+1=(e[v.1.1]'(by simpa using v.1.2)).length:=(by have:=v.2.2;simp at this;omega);have v8:(v.2.1+1)%(e[v.1.1]'(by simpa using v.1.2)).length=0:=(by rw[w9,Nat.mod_self]);rw[y0,v8];split_ifs<;>simp_all
 rcases q n.1.1 (by simpa using n.1.2) n.2.1 (by simpa using n.2.2) with ⟨v0,v2,u0,x⟩;rcases q o.1.1 (by simpa using o.1.2) o.2.1 (by simpa using o.2.2) with ⟨y,v5,w5,u⟩
 have y5:(l.map (fun p=>p.2+M-p.1))[v0]'(by simpa using v2) =
        (l.map (fun p=>p.2+M-p.1))[y]'(by simpa using v5):=by
  simp only[List.getElem_map,x,u];dsimp only at v4;rw[r n,r o] at v4;have h1:=v1 n;have h2:=v1 o;simp only[f,Equiv.ofBijective_apply,g] at v4;omega
 have u5:v0=y:=(List.Nodup.getElem_inj_iff y4).mp y5;exact t n o (by omega)
lemma _v (g:List ℕ) (d:List (List ℕ))
  (b:d.map List.length=g) (e:_a0 g.sum d=true) :
  _CG g:=by
 subst b;rcases _f3 (d.map List.length).sum d e with ⟨_,f,l,_⟩;exact ⟨f,l⟩
lemma getElem_cons_zero_of_eq {α:Type*} (a:α) (l:List α) (i:ℕ)
  (hi:i < (a::l).length) (b:i=0):(a::l)[i]'hi=a:=by
 subst b;rfl
lemma getElem_cons_succ_of_ne {α:Type*} (a:α) (l:List α) (i:ℕ)
  (hi:i < (a::l).length) (h0:i≠0) :
  (a::l)[i]'hi=l[i-1]'(by simp at hi;omega):=by
 cases i with
 | zero=>omega
 | succ n=>rfl
lemma getElem_cons2_of_ge2 {α:Type*} (a b:α) (l:List α) (i:ℕ)
  (hi:i < (a::b::l).length) (h0:i≠0) (h1:i≠1) :
  (a::b::l)[i]'hi=l[i-2]'(by simp at hi;omega):=by
 cases i with
 | zero=>omega
 | succ n =>
  cases n with
  | zero=>omega
  | succ m=>rfl
lemma getElem_cons2_of_eq1 {α:Type*} (a b:α) (l:List α) (i:ℕ)
  (hi:i < (a::b::l).length) (d:i=1) :
  (a::b::l)[i]'hi=b:=by
 subst d;rfl
lemma _s {f:List ℕ} {a b:Vert f} (e:a.1.1=b.1.1) (d:a.2.1=b.2.1) :
  a=b:=by
 rcases a with ⟨⟨c₁,hc₁⟩,⟨p₁,hp₁⟩⟩;rcases b with ⟨⟨c₂,hc₂⟩,⟨p₂,hp₂⟩⟩;dsimp only at e d;subst e;subst d;rfl
lemma _e1 (N:ℕ) (d b g:List ℕ)
  (o:g.sum<=N) (n:g.length=b.length) (r:g.Pairwise (·>=·))
  (t:_SU d b) :
  _CG (d++List.zipWith (fun a e=>a+2*e) b g):=by
 rcases t with ⟨s,f,l,q⟩
 exact (_c1 _).mpr
  (OMA.R_arxiv_1908_11300_R2.theorem_u_lengthen_gdl N d b g o n r s f l q)
lemma _f7:_CG []:=by
 let f:Vert [] ≃ Fin ([]:List ℕ).sum :=
  { toFun:=fun v=>Fin.elim0 v.1
    invFun:=fun i=>Fin.elim0 i
    left_inv:=fun v=>Fin.elim0 v.1
    right_inv:=fun i=>Fin.elim0 i }
 exact ⟨f,fun v=>Fin.elim0 v.1⟩
def _b1 (x:ℕ):List ℕ->List ℕ
 | []=>[x]
 | y::ys=>if y<=x then x::y::ys else y::_b1 x ys
def _e0:List ℕ->List ℕ
 | []=>[]
 | x::xs=>_b1 x (_e0 xs)
lemma _d2 (x:ℕ) (l:List ℕ):(_b1 x l).Perm (x::l):=by
 induction l with
 | nil=>simp[_b1]
 | cons y ys ih =>
  simp only[_b1];split_ifs
  . exact List.Perm.refl _
  . exact (ih.cons y).trans (List.Perm.swap x y ys)
lemma _h4 (l:List ℕ):(_e0 l).Perm l:=by
 induction l with
 | nil=>simp[_e0]
 | cons x xs ih=>exact (_d2 x (_e0 xs)).trans (ih.cons x)
lemma _h3 (x:ℕ) {l:List ℕ} (d:l.Pairwise (·>=·)) :
  (_b1 x l).Pairwise (·>=·):=by
 induction l with
 | nil=>simp[_b1]
 | cons y ys ih =>
  simp only[_b1];rw[List.pairwise_cons] at d;split_ifs with h
  . rw[List.pairwise_cons];refine ⟨?_,List.pairwise_cons.mpr d⟩;intro z b;rcases List.mem_cons.mp b with rfl | b'
    . exact h
    . exact le_trans (d.1 z b') h
  . rw[List.pairwise_cons];refine ⟨?_,ih d.2⟩;intro z b;have b':z ∈ x::ys:=(_d2 x ys).subset b;rcases List.mem_cons.mp b' with rfl | e
    . omega
    . exact d.1 z e
lemma _e8 (l:List ℕ):(_e0 l).Pairwise (·>=·):=by
 induction l with
 | nil=>simp[_e0]
 | cons x xs ih=>exact _h3 x ih
lemma _j3 (d:List ℕ) (b:∀ k ∈ d,5<=k∧k%2=1) :
  List.zipWith (fun a e=>a+2*e) (List.replicate d.length 5) (d.map (fun k=>(k-5)/2))=d:=by
 induction d with
 | nil=>simp
 | cons a tl ih =>
  have ha:=b a List.mem_cons_self;have f:∀ k ∈ tl,5<=k∧k%2=1:=fun k g=>b k (List.mem_cons_of_mem a g);simp only[List.length_cons,List.replicate_succ,List.map_cons,List.zipWith_cons_cons];congr 1
  . omega
  . exact ih f
lemma lengthen_odds5 {e d:List ℕ}
  (n:∀ k ∈ d,5<=k∧k%2=1)
  (u:_SU e (List.replicate d.length 5)) :
  _CG (e++d):=by
 let l:=_e0 d;have f:l.Perm d:=_h4 d;have o:l.length=d.length:=f.length_eq;have g:∀ k ∈ l,5<=k∧k%2=1:=fun k v=>n k (f.subset v);let r:=l.map (fun k=>(k-5)/2)
 have s:r.Pairwise (·>=·):=by
  have q:l.Pairwise (·>=·):=_e8 d;rw[List.pairwise_map];exact q.imp (fun {a b} hab=>by omega)
 have u':_SU e (List.replicate l.length 5):=(by rwa[o])
 have t:=_e1 r.sum e (List.replicate l.length 5) r
  (le_refl _) (by simp[r]) s u'
 rw[_j3 l g] at t;exact _a9 (List.Perm.append_left e f) t
structure _AP2 where
 lo :ℕ
 hi :ℕ
 sl :ℤ
 off:ℤ
def _AP2.f24 (p:_AP2):ℤ :=
 if 0<=p.sl then p.sl*(p.lo:ℤ)+p.off else p.sl*((p.hi:ℤ)-1)+p.off
def _AP2.f25 (p:_AP2):ℤ :=
 if 0<=p.sl then p.sl*((p.hi:ℤ)-1)+p.off else p.sl*(p.lo:ℤ)+p.off
def _AP2.mem (p:_AP2) (d:ℤ):Prop :=
 ∃ j:ℕ,p.lo<=j∧j < p.hi∧d=p.sl*(j:ℤ)+p.off
def _AP2.f23 (p q:_AP2):Prop :=
 (p.f25 < q.f24) ∨
 (q.f25 < p.f24) ∨
 (2 ∣ p.sl∧2 ∣ q.sl∧p.off%2≠q.off%2) ∨
 (3 ∣ p.sl∧3 ∣ q.sl∧p.off%3≠q.off%3)
def _AP2.f34 (p:_AP2) (h:ℕ):Prop :=
 ((h:ℤ)<=p.f24∧1<=p.f24)∨(p.f25<=-(h:ℤ)∧p.f25<=-1)
def _AP2.f22 (p:_AP2):Prop :=
 p.sl≠0∨p.hi<=p.lo+1
lemma _AP2.bounds_of_mem {p:_AP2} {d:ℤ} (h:p.mem d) :
   p.f24<=d∧d<=p.f25:=by
 rcases h with ⟨j,hlo,hhi,rfl⟩;simp only[_AP2.f24,_AP2.f25];split_ifs with hsl
 . constructor<;>nlinarith
 . constructor<;>nlinarith
lemma _AP2.disjoint_of_separated {p q:_AP2} (g:p.f23 q)
   {d:ℤ} (s:p.mem d) (n:q.mem d):False:=by
 have hb1:=p.bounds_of_mem s;have hb2:=q.bounds_of_mem n;rcases g with hlt | hgt | ⟨⟨a,o⟩,⟨b,u⟩,l⟩ | ⟨⟨a,o⟩,⟨b,u⟩,l⟩
 . omega
 . omega
 . rcases s with ⟨j1,_,_,f⟩;rcases n with ⟨j2,_,_,e⟩;rw[o] at f;rw[u] at e;have t:(2*a*(j1:ℤ))%2=0:=(by rw[mul_assoc];exact Int.mul_emod_right 2 _);have r:(2*b*(j2:ℤ))%2=0:=(by rw[mul_assoc];exact Int.mul_emod_right 2 _);omega
 . rcases s with ⟨j1,_,_,f⟩;rcases n with ⟨j2,_,_,e⟩;rw[o] at f;rw[u] at e;have t:(3*a*(j1:ℤ))%3=0:=(by rw[mul_assoc];exact Int.mul_emod_right 3 _);have r:(3*b*(j2:ℤ))%3=0:=(by rw[mul_assoc];exact Int.mul_emod_right 3 _);omega
lemma _AP2.abs_ge_of_absGe {p:_AP2} {h:ℕ} (e:p.f34 h)
   {d:ℤ} (g:p.mem d):(h:ℤ)<=|d|∧d≠0:=by
 have hb:=p.bounds_of_mem g;rcases e with ⟨f,b⟩ | ⟨f,b⟩
 . constructor
   . rw[abs_of_nonneg (by omega)];omega
   . omega
 . constructor
   . rw[abs_of_neg (by omega)];omega
   . omega
lemma _AP2.index_eq_of_eval_eq {p:_AP2} (b:p.f22)
   {j1 j2:ℕ} (h1lo:p.lo<=j1) (h1hi:j1 < p.hi)
   (h2lo:p.lo<=j2) (h2hi:j2 < p.hi)
   (heq:p.sl*(j1:ℤ)+p.off=p.sl*(j2:ℤ)+p.off):j1=j2:=by
 rcases b with d | hsing
 . have:p.sl*(j1:ℤ)=p.sl*(j2:ℤ):=by omega
   have hjeq:(j1:ℤ)=(j2:ℤ):=mul_left_cancel₀ d this;omega
 . omega
def _d3 (p j:ℕ):ℕ :=
 let h:=p/2
 if j < h then 2*j+1 else 2*(j-h)
lemma _m8 {p j:ℕ} (hj:j < p):_d3 p j < p:=by
 simp only[_d3];split_ifs<;>omega
lemma _m0 {p j1 j2:ℕ}
  (b:_d3 p j1=_d3 p j2):j1=j2:=by
 simp only[_d3] at b;split_ifs at b<;>omega
def _l (p j:ℕ):ℕ :=
 let m:=p/2;let c:=m/2+1
 if j < c then 2*j+(m-1)
 else if j < m then 2*j-(m+1)
 else if j < p-c then 2*j+2-m
 else 2*j+2-3*m
lemma _c6 {p j:ℕ} (_hp:8<=p) (hmod:p%6=2) (hj:j < p) :
  _l p j < p:=by
 simp only[_l];split_ifs<;>omega
lemma _f6 {p j1 j2:ℕ} (hp:8<=p) (hmod:p%6=2)
  (h1:j1 < p) (h2:j2 < p) (b:_l p j1=_l p j2):j1=j2:=by
 let m:=p/2;let c:=m/2+1;have hm2:p=2*m:=(by omega);have hcm:m+1<=2*c:=(by omega);have hpc:3*m<=2*(p-c)+2:=(by omega)
 have b':(if j1 < c then 2*j1+(m-1)
    else if j1 < m then 2*j1-(m+1)
    else if j1 < p-c then 2*j1+2-m
    else 2*j1+2-3*m) =
   (if j2 < c then 2*j2+(m-1)
    else if j2 < m then 2*j2-(m+1)
    else if j2 < p-c then 2*j2+2-m
    else 2*j2+2-3*m):=b
 split_ifs at b'<;>omega
def _a3 (p j:ℕ):ℕ :=
 if j < p-1 then _l (p-1) j else p-1
lemma _l2 {p j:ℕ} (hp:9<=p) (hmod:p%6=3) (hj:j < p) :
   _a3 p j < p:=by
 simp only[_a3];split_ifs with h
 . have:=_c6 (p:=p-1) (by omega) (by omega) h;omega
 . omega
lemma _j6 {p j1 j2:ℕ} (hp:9<=p) (hmod:p%6=3)
   (h1:j1 < p) (h2:j2 < p) (b:_a3 p j1=_a3 p j2):j1=j2:=by
 simp only[_a3] at b
 by_cases d:j1 < p-1<;>by_cases e:j2 < p-1
 . rw[_IP d,_IP e] at b;exact _f6 (p:=p-1) (by omega) (by omega) d e b
 . rw[_IP d,_IN e] at b
   have:=_c6 (p:=p-1) (by omega) (by omega) d;omega
 . rw[_IN d,_IP e] at b
   have:=_c6 (p:=p-1) (by omega) (by omega) e;omega
 . omega
def _e (p j:ℕ):ℕ :=
 if p%6=2 then _l p j
 else if p%6=3 then _a3 p j
 else _d3 p j
lemma _k {p j:ℕ} (b:p%6=2->8<=p)
   (d:p%6=3->9<=p) (e:j < p):_e p j < p:=by
 simp only[_e];split_ifs with f h3
 . exact _c6 (b f) f e
 . exact _l2 (d h3) h3 e
 . exact _m8 e
lemma _a2 {p j1 j2:ℕ} (e:p%6=2->8<=p)
   (f:p%6=3->9<=p) (l:j1 < p) (g:j2 < p)
   (b:_e p j1=_e p j2):j1=j2:=by
 simp only[_e] at b;split_ifs at b with d h3m
 . exact _f6 (e d) d l g b
 . exact _j6 (f h3m) h3m l g b
 . exact _m0 b
def _i (p:ℕ) (s:Fin 4) (j:ℕ):ℕ :=
 match s.1 with
 | 0=>_e p j
 | 1=>p-1 - _e p j
 | 2=>_e p (p-1 - j)
 | _=>p-1 - _e p (p-1 - j)
lemma _b3 {p j:ℕ} (s:Fin 4) (d:p%6=2->8<=p)
  (f:p%6=3->9<=p) (l:j < p):_i p s j < p:=by
 have e:=_k d f l;have b:=_k d f (j:=p-1 - j) (by omega);rcases s with ⟨g,hsv⟩
 match g with
 | 0=>exact e
 | 1=>simp only[_i];omega
 | 2=>exact b
 | 3=>simp only[_i];omega
 | n+4=>omega
lemma _b8 {p j1 j2:ℕ} (s:Fin 4) (b:p%6=2->8<=p)
  (d:p%6=3->9<=p) (o:j1 < p) (l:j2 < p)
  (e:_i p s j1=_i p s j2):j1=j2:=by
 have g:=_k b d o;have f:=_k b d l;have g':=_k b d (j:=p-1 - j1) (by omega);have f':=_k b d (j:=p-1 - j2) (by omega);rcases s with ⟨q,hsv⟩
 match q with
 | 0=>exact _a2 b d o l e
 | 1=>simp only[_i] at e;exact _a2 b d o l (by omega)
 | 2 =>
  simp only[_i] at e
  have:=_a2 b d (j1:=p-1 - j1) (j2:=p-1 - j2) (by omega) (by omega) e
  omega
 | 3 =>
  simp only[_i] at e
  have:=_a2 b d (j1:=p-1 - j1) (j2:=p-1 - j2) (by omega) (by omega) (by omega)
  omega
 | n+4=>omega
def _h8 (p:ℕ) (b:Fin 3) (s:Fin 4) (j:ℕ):ℕ :=
 match b.1 with
 | 0=>j
 | 1=>p-1 - j
 | _=>_i p s j
lemma _q6 {p j:ℕ} (f:Fin 3) (s:Fin 4) (b:p%6=2->8<=p)
  (d:p%6=3->9<=p) (e:j < p):_h8 p f s j < p:=by
 rcases f with ⟨g,hmv⟩
 match g with
 | 0=>exact e
 | 1=>simp only[_h8];omega
 | 2=>exact _b3 s b d e
 | n+3=>omega
lemma _n3 {p j1 j2:ℕ} (e:Fin 3) (s:Fin 4) (f:p%6=2->8<=p)
  (d:p%6=3->9<=p) (o:j1 < p) (g:j2 < p)
  (b:_h8 p e s j1=_h8 p e s j2):j1=j2:=by
 rcases e with ⟨l,hmv⟩
 match l with
 | 0=>exact b
 | 1=>simp only[_h8] at b;omega
 | 2=>exact _b8 s f d o g b
 | n+3=>omega
def _b0 (p L Mm1:ℕ) (b f19:Bool) (d:Fin 3) (s:Fin 4) (j:ℕ):ℕ :=
 if !b then L+_h8 p d s j
 else match d.1 with
 | 2 =>
  let v:=_i p s j
  if v=p-1 then Mm1 else L+v
 | 0 =>
  if f19 then (if j=p-1 then Mm1 else L+j)
  else (if j=0 then Mm1 else L+(j-1))
 | _ =>
  if f19 then (if j=p-1 then Mm1 else L+(p-2 - j))
  else (if j=0 then Mm1 else L+(p-1 - j))
lemma bandVal_mem {p L Mm1 j:ℕ} {b f19:Bool} {d:Fin 3} {s:Fin 4}
  (e:p%6=2->8<=p) (f:p%6=3->9<=p) (l:j < p) :
  (b=false∧L<=_b0 p L Mm1 b f19 d s j∧_b0 p L Mm1 b f19 d s j < L+p) ∨
  (b=true∧((L<=_b0 p L Mm1 b f19 d s j∧_b0 p L Mm1 b f19 d s j < L+p-1) ∨
    _b0 p L Mm1 b f19 d s j=Mm1)):=by
 cases b with
 | false =>
  left;have g:=_q6 d s e f l;simp only[_b0,Bool.not_false,↓reduceIte];exact ⟨trivial,by omega,by omega⟩
 | true =>
  right;refine ⟨rfl,?_⟩;rcases d with ⟨o,hmv⟩
  match o with
  | 0 =>
   simp only[_b0,_N,_F,↓reduceIte]
   cases f19<;>split_ifs<;>omega
  | 1 =>
   simp only[_b0,_N,_F,↓reduceIte]
   cases f19<;>split_ifs<;>omega
  | 2 =>
   have g:=_b3 s e f l;simp only[_b0,_N,_F,↓reduceIte];split_ifs<;>omega
  | n+3=>omega
lemma bandVal_inj {p L Mm1 j1 j2:ℕ} {b f19:Bool} {l:Fin 3} {s:Fin 4}
  (e:p%6=2->8<=p) (f:p%6=3->9<=p)
  (hMm1:L+p-1<=Mm1)
  (o:j1 < p) (g:j2 < p)
  (d:_b0 p L Mm1 b f19 l s j1=_b0 p L Mm1 b f19 l s j2) :
  j1=j2:=by
 cases b with
 | false =>
  simp only[_b0,Bool.not_false,↓reduceIte] at d;exact _n3 l s e f o g (by omega)
 | true =>
  rcases l with ⟨q,hmv⟩
  match q with
  | 0 =>
   simp only[_b0,_N,_F,↓reduceIte] at d
   cases f19<;>split_ifs at d<;>omega
  | 1 =>
   simp only[_b0,_N,_F,↓reduceIte] at d
   cases f19<;>split_ifs at d<;>omega
  | 2 =>
   have hlt1:=_b3 s e f o;have hlt2:=_b3 s e f g;simp only[_b0,_N,_F,↓reduceIte] at d;split_ifs at d with ha hb
   . exact _b8 s e f o g (by omega)
   . omega
   . omega
   . exact _b8 s e f o g (by omega)
  | n+3=>omega
lemma _r9 {α β γ:Type*} (f:α->β) (d:α->γ) (reg:β->γ)
  (b:∀ a,reg (f a)=d a)
  (e:∀ a₁ a₂,d a₁=d a₂->f a₁=f a₂->a₁=a₂) :
  _IJ f:=fun a₁ a₂ h =>
 e a₁ a₂ (by rw[<- b a₁,<- b a₂,h]) h
lemma _c0 {α:Type*} {l:List (α × _AP2)}
   (b:(l.map Prod.snd).Pairwise _AP2.f23)
   {i j:Fin l.length} {d:ℤ}
   (hi:(l[i]).2.mem d) (g:(l[j]).2.mem d):i=j:=by
 have b':=List.pairwise_iff_getElem.mp b;by_contra hne;rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with f | e
 . exact _AP2.disjoint_of_separated (by simpa using b' i.1 j.1 (by simp) (by simp) f) hi g
 . exact _AP2.disjoint_of_separated (by simpa using b' j.1 i.1 (by simp) (by simp) e) g hi
structure _A3 where
 c0:ℤ
 c1:ℤ
 c2:ℤ
deriving DecidableEq
def _A3.eval (L:_A3) (k m:ℤ):ℤ:=L.c0+L.c1*k+L.c2*m
def aC (c:ℤ):_A3:=⟨c,0,0⟩
def _d6 (x y:_A3):_A3:=⟨x.c0+y.c0,x.c1+y.c1,x.c2+y.c2⟩
def _y (x y:_A3):_A3:=⟨x.c0-y.c0,x.c1-y.c1,x.c2-y.c2⟩
def _t0 (x:_A3):_A3:=⟨-x.c0,-x.c1,-x.c2⟩
def aSc (c:ℤ) (x:_A3):_A3:=⟨c*x.c0,c*x.c1,c*x.c2⟩
lemma _A3.f28 (c k m:ℤ):(aC c).eval k m=c:=by simp[_A3.eval,aC]
lemma _A3.f29 (x y:_A3) (k m:ℤ):(_d6 x y).eval k m=x.eval k m+y.eval k m:=by
 simp only[_A3.eval,_d6];ring
lemma _A3.f30 (x y:_A3) (k m:ℤ):(_y x y).eval k m=x.eval k m-y.eval k m:=by
 simp only[_A3.eval,_y];ring
lemma _A3.f31 (x:_A3) (k m:ℤ):(_t0 x).eval k m=-x.eval k m:=by
 simp only[_A3.eval,_t0];ring
lemma _A3.f32 (c:ℤ) (x:_A3) (k m:ℤ):(aSc c x).eval k m=c*x.eval k m:=by
 simp only[_A3.eval,aSc];ring
def _h1 (x:_A3) (b:ℤ):_A3 :=
 ⟨(x.c0-b)/2,x.c1/2,x.c2/2⟩
def _a1 (x:_A3) (b:ℤ):Bool :=
 decide ((x.c0-b)%2=0)&&decide (x.c1%2=0)&&decide (x.c2%2=0)
lemma _A3.f33 {x:_A3} {b k m:ℤ} (e:_a1 x b=true) :
  2*(_h1 x b).eval k m+b=x.eval k m:=by
 simp only[_a1,_A,_D] at e;rcases e with ⟨⟨g,f⟩,d⟩;have g':2*((x.c0-b)/2)+b=x.c0:=(by omega);have f':2*(x.c1/2)=x.c1:=(by omega);have d':2*(x.c2/2)=x.c2:=(by omega);have h1k:2*(x.c1/2*k)=x.c1*k:=(by rw[<- mul_assoc,f']);have h2m:2*(x.c2/2*m)=x.c2*m:=(by rw[<- mul_assoc,d']);simp only[_A3.eval,_h1];linarith
def _p (L:_A3) (b f37 f38 f39 f40 f41 f42 f43:ℤ):Bool :=
 if L.c2==0 then
  if L.c1==0 then decide (b<=L.c0)
  else decide (0<=L.c1)&&decide (b<=L.c0+f37*L.c1)
 else
  let c0:=L.c0-b
  if 0<=L.c2 then
   let sl:=L.c1*f39+L.c2*f38;decide (0<=sl)&&decide (0<=c0*f39+L.c2*f40+f37*sl)
  else
   let sl:=L.c1*f42+L.c2*f41;decide (0<=sl)&&decide (0<=c0*f42+L.c2*f43+f37*sl)
lemma _u {L:_A3} {b f37 f38 f39 f40 f41 f42 f43 k m:ℤ}
   (hqlo:0 < f39) (hqhi:0 < f42)
   (s:f37<=k) (u:f38*k+f40<=f39*m) (q:f42*m<=f41*k+f43)
   (e:_p L b f37 f38 f39 f40 f41 f42 f43=true) :
   b<=L.eval k m:=by
 simp only[_p] at e;split_ifs at e with g hc10 hc2
 . have o:L.c2=0:=_BE.mp g;have r:L.c1=0:=_BE.mp hc10;simp only[_A3.eval,r,o,zero_mul,add_zero];exact _U e
 . have o:L.c2=0:=_BE.mp g;simp only[_A,_D] at e;have f:f37*L.c1<=k*L.c1:=Int.mul_le_mul_of_nonneg_right s e.1;simp only[_A3.eval,o,zero_mul,add_zero];linarith [e.2]
 . simp only[_A,_D] at e;rcases e with ⟨l,v⟩
   have r:0<=(L.eval k m-b)*f39:=by
    have f:L.c2*(f38*k+f40)<=L.c2*(f39*m) :=
     Int.mul_le_mul_of_nonneg_left u hc2
    have n:f37*(L.c1*f39+L.c2*f38)<=k*(L.c1*f39+L.c2*f38) :=
     Int.mul_le_mul_of_nonneg_right s l
    have t:(L.eval k m-b)*f39 =
      (L.c0-b)*f39+k*(L.c1*f39+L.c2*f38)+(L.c2*(f39*m)-L.c2*(f38*k)):=by
     simp only[_A3.eval];ring
    linarith
   nlinarith
 . simp only[_A,_D] at e;rcases e with ⟨l,v⟩;have d:0<=-L.c2:=(by omega)
   have r:0<=(L.eval k m-b)*f42:=by
    have f:(-L.c2)*(f42*m)<=(-L.c2)*(f41*k+f43) :=
     Int.mul_le_mul_of_nonneg_left q d
    have n:f37*(L.c1*f42+L.c2*f41)<=k*(L.c1*f42+L.c2*f41) :=
     Int.mul_le_mul_of_nonneg_right s l
    have t:(L.eval k m-b)*f42 =
      (L.c0-b)*f42+k*(L.c1*f42+L.c2*f41)+((-L.c2)*(f41*k)-(-L.c2)*(f42*m)):=by
     simp only[_A3.eval];ring
    linarith
   nlinarith
def _f (A B:_A3) (b f37 f38 f39 f40 f41 f42 f43:ℤ):Bool :=
 let c2:=A.c2-B.c2
 if c2==0 then
  let c1:=A.c1-B.c1
  if c1==0 then decide (b<=A.c0-B.c0)
  else decide (0<=c1)&&decide (b<=A.c0-B.c0+f37*c1)
 else
  let c0:=A.c0-B.c0-b
  if 0<=c2 then
   let sl:=(A.c1-B.c1)*f39+c2*f38;decide (0<=sl)&&decide (0<=c0*f39+c2*f40+f37*sl)
  else
   let sl:=(A.c1-B.c1)*f42+c2*f41;decide (0<=sl)&&decide (0<=c0*f42+c2*f43+f37*sl)
lemma _t {A B:_A3} {b f37 f38 f39 f40 f41 f42 f43 k m:ℤ}
  (e:0 < f39) (d:0 < f42)
  (l:f37<=k) (g:f38*k+f40<=f39*m) (f:f42*m<=f41*k+f43)
  (n:_f A B b f37 f38 f39 f40 f41 f42 f43=true) :
  b<=A.eval k m-B.eval k m:=by
 have h:=_u e d l g f (L:=_y A B) n;rwa[_A3.f30] at h
def _b9 (L:_A3) (b f37 f38 f39 f40 f41 f42 f43:ℤ):Bool :=
 _p (_t0 L) (-b) f37 f38 f39 f40 f41 f42 f43
lemma _d9 {L:_A3} {b f37 f38 f39 f40 f41 f42 f43 k m:ℤ}
  (e:0 < f39) (d:0 < f42)
  (l:f37<=k) (g:f38*k+f40<=f39*m) (f:f42*m<=f41*k+f43)
  (n:_b9 L b f37 f38 f39 f40 f41 f42 f43=true) :
  L.eval k m<=b:=by
 have h:=_u e d l g f n;rw[_A3.f31] at h;omega
structure _SP where
 lo:_A3
 hi:_A3
 sl:ℤ
 off:_A3
deriving DecidableEq
def _SP.f35 (b:_SP) (k m:ℤ):_AP2 :=
 ⟨(b.lo.eval k m).toNat,(b.hi.eval k m).toNat,b.sl,b.off.eval k m⟩
def _SP.f20 (b:_SP):_A3 :=
 if 0<=b.sl then _d6 (aSc b.sl b.lo) b.off
 else _d6 (aSc b.sl (_y b.hi (aC 1))) b.off
def _SP.f21 (b:_SP):_A3 :=
 if 0<=b.sl then _d6 (aSc b.sl (_y b.hi (aC 1))) b.off
 else _d6 (aSc b.sl b.lo) b.off
lemma _SP.toAP_min_max {b:_SP} {k m:ℤ}
  (d:0<=b.lo.eval k m) (hdiff:1<=b.hi.eval k m-b.lo.eval k m) :
  (b.f35 k m).f24=b.f20.eval k m ∧
  (b.f35 k m).f25=b.f21.eval k m:=by
 have e:((b.lo.eval k m).toNat:ℤ)=b.lo.eval k m:=_TN d;have g:0<=b.hi.eval k m:=(by omega);have f:((b.hi.eval k m).toNat:ℤ)=b.hi.eval k m:=_TN g;simp only[_SP.f35,_AP2.f24,_AP2.f25,_SP.f20,_SP.f21,e,f]
 split_ifs with hsl <;>
  simp only[_A3.f29,_A3.f32,_A3.f30,_A3.f28,and_self]
def _SP.f0 (b:_SP):_SP :=
 if b.f20==b.f21 then ⟨b.lo,b.hi,0,b.f20⟩ else b
lemma _SP.normSingleton_eval {b:_SP} {k m:ℤ} {j:ℕ}
   (g:0<=b.lo.eval k m) (q:1<=b.hi.eval k m-b.lo.eval k m)
   (hlo:(b.lo.eval k m).toNat<=j) (hhi:j < (b.hi.eval k m).toNat) :
   b.sl*(j:ℤ)+b.off.eval k m =
    b.f0.sl*(j:ℤ)+b.f0.off.eval k m ∧
   b.f0.lo=b.lo∧b.f0.hi=b.hi:=by
 simp only[_SP.f0];split_ifs with o
 . have o':b.f20=b.f21:=_BE.mp o;have n:=_SP.toAP_min_max g q;have l:((b.lo.eval k m).toNat:ℤ)=b.lo.eval k m:=_TN g;have f:((b.hi.eval k m).toNat:ℤ)=b.hi.eval k m:=_TN (by omega);have hj_ge:b.lo.eval k m<=(j:ℤ):=(by omega);have hj_le:(j:ℤ)<=b.hi.eval k m-1:=(by omega);have e:(b.f35 k m).f24=(b.f35 k m).f25:=(by rw[n.1,n.2,o']);simp only[_SP.f35,_AP2.f24,_AP2.f25,l,f] at e
   have r:b.sl*(j:ℤ)+b.off.eval k m=(b.f35 k m).f24:=by
    simp only[_SP.f35,_AP2.f24,l,f];split_ifs at e ⊢ with hsl
    . by_cases t:b.sl=0
      . rw[t];simp
      . have u:b.lo.eval k m=b.hi.eval k m-1:=by
         have s:b.sl*(b.lo.eval k m-(b.hi.eval k m-1))=0:=(by linarith);rcases mul_eq_zero.mp s with h | h<;>omega
        have d:(j:ℤ)=b.lo.eval k m:=(by omega);rw[d]
    . have u:b.lo.eval k m=b.hi.eval k m-1:=by
        have s:b.sl*(b.lo.eval k m-(b.hi.eval k m-1))=0:=(by linarith);rcases mul_eq_zero.mp s with h | h<;>omega
      have d:(j:ℤ)=b.hi.eval k m-1:=(by omega);rw[d]
   refine ⟨?_,rfl,rfl⟩;simp only[zero_mul,zero_add];rw[r,n.1]
 . exact ⟨rfl,rfl,rfl⟩
def _e3 (d:_SP) (f15:_A3) (f37 f38 f39 f40 f41 f42 f43:ℤ):Bool :=
 let b:=d.f0;let mn:=b.f20;let mx:=b.f21
 _p d.lo 0 f37 f38 f39 f40 f41 f42 f43 &&
 _p (_y d.hi d.lo) 1 f37 f38 f39 f40 f41 f42 f43 &&
 (decide (b.sl≠0)||_b9 (_y d.hi d.lo) 1 f37 f38 f39 f40 f41 f42 f43) &&
 ((_p (_y mn f15) 0 f37 f38 f39 f40 f41 f42 f43 &&
   _p mn 1 f37 f38 f39 f40 f41 f42 f43) ||
  (_b9 (_d6 mx f15) 0 f37 f38 f39 f40 f41 f42 f43 &&
   _b9 mx (-1) f37 f38 f39 f40 f41 f42 f43))
structure _g where
 sl:ℤ
 off:_A3
 mn:_A3
 mx:_A3
def _c2 (b:_SP):_g :=
 let p:=b.f0
 ⟨p.sl,p.off,p.f20,p.f21⟩
def _w (d b:_g) (f37 f38 f39 f40 f41 f42 f43:ℤ):Bool :=
 _f d.mn b.mx 1 f37 f38 f39 f40 f41 f42 f43 ||
 (decide (d.sl%2=0)&&decide (b.sl%2=0) &&
  decide ((d.off.c1-b.off.c1)%2=0)&&decide ((d.off.c2-b.off.c2)%2=0) &&
  decide ((d.off.c0-b.off.c0)%2≠0)) ||
 (decide (d.sl%3=0)&&decide (b.sl%3=0) &&
  decide ((d.off.c1-b.off.c1)%3=0)&&decide ((d.off.c2-b.off.c2)%3=0) &&
  decide ((d.off.c0-b.off.c0)%3≠0))
def _b6 (d b:_g) (f37 f38 f39 f40 f41 f42 f43:ℤ):Bool :=
 _f b.mn d.mx 1 f37 f38 f39 f40 f41 f42 f43 ||
 _w d b f37 f38 f39 f40 f41 f42 f43
def _i5 (b d:_SP) (f37 f38 f39 f40 f41 f42 f43:ℤ):Bool :=
 _b6 (_c2 b) (_c2 d) f37 f38 f39 f40 f41 f42 f43
def _z (b:List _g) (f37 f38 f39 f40 f41 f42 f43:ℤ):Bool :=
 match b with
 | []=>true
 | p::rest =>
  rest.all (fun q=>_b6 p q f37 f38 f39 f40 f41 f42 f43) &&
  _z rest f37 f38 f39 f40 f41 f42 f43
def _i8 (x:ℤ × _g):List (ℤ × _g)->List (ℤ × _g)
 | []=>[x]
 | y::ys=>if decide (x.1<=y.1) then x::y::ys else y::_i8 x ys
def _k4:List (ℤ × _g)->List (ℤ × _g)
 | []=>[]
 | x::xs=>_i8 x (_k4 xs)
def _o5 (e b:ℤ) (d:List _g):List _g :=
 (_k4 (d.map fun p=>(p.mn.eval e b,p))).map Prod.snd
def _d4 (f37 f38 f39 f40 f41 f42 f43:ℤ):List _g->Bool
 | []=>true
 | [_]=>true
 | p::q::rest=>_f q.mn p.mn 0 f37 f38 f39 f40 f41 f42 f43&&_d4 f37 f38 f39 f40 f41 f42 f43 (q::rest)
def _i7 (p:_g) (f37 f38 f39 f40 f41 f42 f43:ℤ):List _g->Bool
 | []=>true
 | q::rest =>
  if _f q.mn p.mx 1 f37 f38 f39 f40 f41 f42 f43 then true
  else _w p q f37 f38 f39 f40 f41 f42 f43&&_i7 p f37 f38 f39 f40 f41 f42 f43 rest
def _i6 (f37 f38 f39 f40 f41 f42 f43:ℤ):List _g->Bool
 | []=>true
 | p::rest=>_i7 p f37 f38 f39 f40 f41 f42 f43 rest&&_i6 f37 f38 f39 f40 f41 f42 f43 rest
def _a8 (b:List _g) (f37 f38 f39 f40 f41 f42 f43:ℤ):Bool :=
 let d:=_o5 f37 ((f38*f37+f40+f39-1)/f39) b
 if _d4 f37 f38 f39 f40 f41 f42 f43 d then _i6 f37 f38 f39 f40 f41 f42 f43 d
 else _z b f37 f38 f39 f40 f41 f42 f43
def _e2 (b:List _SP) (f15:_A3) (f37 f38 f39 f40 f41 f42 f43:ℤ):Bool :=
 b.all (fun p=>_e3 p f15 f37 f38 f39 f40 f41 f42 f43) &&
 _a8 (b.map _c2) f37 f38 f39 f40 f41 f42 f43
lemma _g2 {l:_SP} {f15:_A3} {f37 f38 f39 f40 f41 f42 f43 k m:ℤ} {h:ℕ}
   (b:0 < f39) (e:0 < f42)
   (v:f37<=k) (o:f38*k+f40<=f39*m) (n:f42*m<=f41*k+f43)
   (hh:f15.eval k m=(h:ℤ))
   (z:_e3 l f15 f37 f38 f39 f40 f41 f42 f43=true) :
   0<=l.lo.eval k m ∧
   1<=l.hi.eval k m-l.lo.eval k m ∧
   (l.f0.f35 k m).f22 ∧
   (l.f0.f35 k m).f34 h:=by
 simp only[_e3,_A,_O,_D] at z;rcases z with ⟨⟨⟨t,u⟩,r⟩,s⟩;have q:0<=l.lo.eval k m:=_u b e v o n t
 have f:1<=l.hi.eval k m-l.lo.eval k m:=by
   have:=_u b e v o n u
   rwa[_A3.f30] at this
 have d:l.f0.lo=l.lo:=by
   simp only[_SP.f0];split_ifs<;>rfl
 have g:l.f0.hi=l.hi:=by
   simp only[_SP.f0];split_ifs<;>rfl
 have q':0<=l.f0.lo.eval k m:=(by rw[d];exact q)
 have f':1<=l.f0.hi.eval k m-l.f0.lo.eval k m:=by
   rw[d,g];exact f
 have w:=_SP.toAP_min_max q' f';refine ⟨q,f,?_,?_⟩
 . rcases r with v0 | y
   . left;exact v0
   . right;have x:=_d9 b e v o n y;rw[_A3.f30] at x;simp only[_SP.f35,d,g];omega
 . rcases s with ⟨x,h2⟩ | ⟨x,h2⟩
   . left;have ha:=_u b e v o n x;have z':=_u b e v o n h2;rw[_A3.f30,hh] at ha;rw[w.1];omega
   . right;have ha:=_d9 b e v o n x;have z':=_d9 b e v o n h2;rw[_A3.f29,hh] at ha;rw[w.2];omega
def _g9 (k m:ℤ) (b d:_g):Prop :=
 b.mx.eval k m < d.mn.eval k m∨d.mx.eval k m < b.mn.eval k m ∨
 (2 ∣ b.sl∧2 ∣ d.sl∧b.off.eval k m%2≠d.off.eval k m%2) ∨
 (3 ∣ b.sl∧3 ∣ d.sl∧b.off.eval k m%3≠d.off.eval k m%3)
lemma _p2 {k m:ℤ} {g f:_g} (h:_g9 k m g f):_g9 k m f g:=by
 rcases h with h | h | ⟨d,b,e⟩ | ⟨d,b,e⟩
 . exact Or.inr (Or.inl h)
 . exact Or.inl h
 . exact Or.inr (Or.inr (Or.inl ⟨b,d,e.symm⟩))
 . exact Or.inr (Or.inr (Or.inr ⟨b,d,e.symm⟩))
lemma _j1 {b e:_g} {k m d:ℤ}
  (t:b.sl%d=0) (n:e.sl%d=0)
  (r:(b.off.c1-e.off.c1)%d=0) (q:(b.off.c2-e.off.c2)%d=0)
  (s:(b.off.c0-e.off.c0)%d≠0) :
  d ∣ b.sl∧d ∣ e.sl∧b.off.eval k m%d≠e.off.eval k m%d:=by
 simp only[_A3.eval];refine ⟨_DZ t,_DZ n,fun f=>?_⟩;rcases _DZ r with ⟨v,o⟩;rcases _DZ q with ⟨w,u⟩
 have l:(b.off.c0+b.off.c1*k+b.off.c2*m)-(e.off.c0+e.off.c1*k+e.off.c2*m) =
   (b.off.c0-e.off.c0)+d*(v*k+w*m):=by linear_combination k*o+m*u
 have g:((b.off.c0+b.off.c1*k+b.off.c2*m)-(e.off.c0+e.off.c1*k+e.off.c2*m))%d=0:=by
  rw[Int.sub_emod,f,sub_self,Int.zero_emod]
 rw[l,Int.add_mul_emod_self_left] at g;exact s g
lemma _a4 {u t:_g} {f37 f38 f39 f40 f41 f42 f43 k m:ℤ}
   (l:0 < f39) (n:0 < f42)
   (v:f37<=k) (s:f38*k+f40<=f39*m) (q:f42*m<=f41*k+f43)
   (r:_w u t f37 f38 f39 f40 f41 f42 f43=true) :
   _g9 k m u t:=by
 dsimp only[_w] at r;simp only[_O,_A] at r;rcases r with (o | ⟨⟨⟨⟨g,f⟩,d⟩,b⟩,e⟩) | ⟨⟨⟨⟨g,f⟩,d⟩,b⟩,e⟩
 . right;left;have h:=_t l n v s q o;omega
 . right;right;left;exact _j1 (_U g) (_U f) (_U d) (_U b) (_U e)
 . right;right;right;exact _j1 (_U g) (_U f) (_U d) (_U b) (_U e)
lemma _c9 {q n:_g} {f37 f38 f39 f40 f41 f42 f43 k m:ℤ}
   (d:0 < f39) (b:0 < f42)
   (o:f37<=k) (g:f38*k+f40<=f39*m) (f:f42*m<=f41*k+f43)
   (r:_b6 q n f37 f38 f39 f40 f41 f42 f43=true) :
   _g9 k m q n:=by
 simp only[_b6,_O] at r;rcases r with l | e
 . left;have h:=_t d b o g f l;omega
 . exact _a4 d b o g f e
lemma checkPairSepBool_sound {b d:_SP} {f37 f38 f39 f40 f41 f42 f43 k m:ℤ}
  (g:0 < f39) (q:0 < f42)
  (w:f37<=k) (u:f38*k+f40<=f39*m) (r:f42*m<=f41*k+f43)
  (n:0<=b.lo.eval k m) (s:1<=b.hi.eval k m-b.lo.eval k m)
  (o:0<=d.lo.eval k m) (t:1<=d.hi.eval k m-d.lo.eval k m)
  (v:_i5 b d f37 f38 f39 f40 f41 f42 f43=true) :
  _AP2.f23 (b.f0.f35 k m) (d.f0.f35 k m):=by
 have l:=_c9 g q w u r v;have hlo1':0<=b.f0.lo.eval k m:=(by simp only[_SP.f0];split_ifs<;>exact n);have hd1':1<=b.f0.hi.eval k m-b.f0.lo.eval k m:=(by simp only[_SP.f0];split_ifs<;>exact s);have hlo2':0<=d.f0.lo.eval k m:=(by simp only[_SP.f0];split_ifs<;>exact o);have hd2':1<=d.f0.hi.eval k m-d.f0.lo.eval k m:=(by simp only[_SP.f0];split_ifs<;>exact t);have e:=_SP.toAP_min_max hlo1' hd1';have f:=_SP.toAP_min_max hlo2' hd2';dsimp only[_g9,_c2] at l;dsimp only[_AP2.f23];rw[e.1,e.2,f.1,f.2];exact l
lemma _k8 (x:ℤ × _g) (b:List (ℤ × _g)) :
  (_i8 x b).Perm (x::b):=by
 induction b with
 | nil=>exact List.Perm.refl _
 | cons y ys ih =>
  dsimp only[_i8];split_ifs
  . exact List.Perm.refl _
  . exact (ih.cons y).trans (List.Perm.swap x y ys)
lemma _k3 (b:List (ℤ × _g)):(_k4 b).Perm b:=by
 induction b with
 | nil=>exact List.Perm.refl _
 | cons x b ih=>exact (_k8 x _).trans (ih.cons x)
lemma _l8 (e d:ℤ) (b:List _g) :
  (_o5 e d b).Perm b:=by
 simpa[_o5,List.map_map,Function.comp_def] using (_k3 (b.map fun p=>(p.mn.eval e d,p))).map Prod.snd
lemma _h6 {f37 f38 f39 f40 f41 f42 f43:ℤ} {p:_g} {b:List _g}
  (d:_d4 f37 f38 f39 f40 f41 f42 f43 (p::b)=true) :
  _d4 f37 f38 f39 f40 f41 f42 f43 b=true:=by
 cases b with
 | nil=>rfl
 | cons q tl=>simp only[_d4,_A] at d;exact d.2
lemma _l6 {f37 f38 f39 f40 f41 f42 f43 k m:ℤ}
  (e:0 < f39) (f:0 < f42)
  (t:f37<=k) (s:f38*k+f40<=f39*m) (o:f42*m<=f41*k+f43) :
  ∀ {p:_g} {b:List _g},
  _d4 f37 f38 f39 f40 f41 f42 f43 (p::b)=true ->
  ∀ q ∈ b,p.mn.eval k m<=q.mn.eval k m:=by
 intro p b
 induction b generalizing p with
 | nil=>intro _ q g;simp at g
 | cons r tl ih =>
  intro n q g;simp only[_d4,_A] at n
  have d:p.mn.eval k m<=r.mn.eval k m:=by
    have h:=_t e f t s o n.1;omega
  rcases List.mem_cons.mp g with rfl | l
  . exact d
  . exact le_trans d (ih n.2 q l)
lemma _j4 {f37 f38 f39 f40 f41 f42 f43 k m:ℤ}
  (d:0 < f39) (e:0 < f42)
  (t:f37<=k) (l:f38*k+f40<=f39*m) (g:f42*m<=f41*k+f43)
  {p:_g}:∀ {b:List _g},
  _d4 f37 f38 f39 f40 f41 f42 f43 b=true ->
  _i7 p f37 f38 f39 f40 f41 f42 f43 b=true ->
  ∀ q ∈ b,_g9 k m p q:=by
 intro b
 induction b with
 | nil=>intro _ _ q s;simp at s
 | cons r tl ih =>
  intro u hs q s;simp only[_i7] at hs;split_ifs at hs with o
  . have n:p.mx.eval k m < r.mn.eval k m:=by
      have h:=_t d e t l g o;omega
    rcases List.mem_cons.mp s with rfl | f
    . exact Or.inl n
    . exact Or.inl (lt_of_lt_of_le n (_l6 d e t l g u q f))
  . simp only[_A] at hs;rcases List.mem_cons.mp s with rfl | f
    . exact _a4 d e t l g hs.1
    . exact ih (_h6 u) hs.2 q f
lemma _j5 {f37 f38 f39 f40 f41 f42 f43 k m:ℤ}
  (d:0 < f39) (f:0 < f42)
  (n:f37<=k) (l:f38*k+f40<=f39*m) (g:f42*m<=f41*k+f43) :
  ∀ {b:List _g},
  _d4 f37 f38 f39 f40 f41 f42 f43 b=true ->
  _i6 f37 f38 f39 f40 f41 f42 f43 b=true ->
  b.Pairwise (_g9 k m):=by
 intro b
 induction b with
 | nil=>intro _ _;simp
 | cons p rest ih =>
  intro o hs;simp only[_i6,_A] at hs;have e:=_h6 o;exact List.pairwise_cons.mpr ⟨_j4 d f n l g e hs.1,ih e hs.2⟩
lemma _e4 {f37 f38 f39 f40 f41 f42 f43 k m:ℤ}
  (e:0 < f39) (d:0 < f42)
  (n:f37<=k) (g:f38*k+f40<=f39*m) (f:f42*m<=f41*k+f43) :
  ∀ {b:List _g},
  _z b f37 f38 f39 f40 f41 f42 f43=true ->
  b.Pairwise (_g9 k m):=by
 intro b
 induction b with
 | nil=>intro _;simp
 | cons p rest ih =>
  intro hs;simp only[_z,_A,_AL] at hs;exact List.pairwise_cons.mpr ⟨fun q l=>_c9 e d n g f (hs.1 q l),ih hs.2⟩
lemma _d1 {g:List _SP} {f37 f38 f39 f40 f41 f42 f43 k m:ℤ}
  (o:0 < f39) (r:0 < f42)
  (hk:f37<=k) (x:f38*k+f40<=f39*m) (u:f42*m<=f41*k+f43)
  (e:∀ sp ∈ g,0<=sp.lo.eval k m∧1<=sp.hi.eval k m-sp.lo.eval k m)
  (d:_a8 (g.map _c2) f37 f38 f39 f40 f41 f42 f43=true) :
  (g.map (fun sp=>sp.f0.f35 k m)).Pairwise _AP2.f23:=by
 have b:(g.map _c2).Pairwise (_g9 k m):=by
  simp only[_a8] at d;split_ifs at d with s
  . exact ((_l8 _ _ _).pairwise_iff (fun h=>_p2 h)).mp (_j5 o r hk x u s d)
  . exact _e4 o r hk x u d
 rw[List.pairwise_map] at b ⊢;refine List.Pairwise.imp_of_mem ?_ b;intro f l z y v;have t:=e f z;have w:=e l y;have hlo1':0<=f.f0.lo.eval k m:=(by simp only[_SP.f0];split_ifs<;>exact t.1);have hd1':1<=f.f0.hi.eval k m-f.f0.lo.eval k m:=(by simp only[_SP.f0];split_ifs<;>exact t.2);have hlo2':0<=l.f0.lo.eval k m:=(by simp only[_SP.f0];split_ifs<;>exact w.1);have hd2':1<=l.f0.hi.eval k m-l.f0.lo.eval k m:=(by simp only[_SP.f0];split_ifs<;>exact w.2);have n:=_SP.toAP_min_max hlo1' hd1';have q:=_SP.toAP_min_max hlo2' hd2';dsimp only[_g9,_c2] at v;dsimp only[_AP2.f23];rw[n.1,n.2,q.1,q.2];exact v
def _f2 (b:List _SP) (k m:ℤ) (p:ℕ) (f:ℕ->ℤ):Prop :=
 ∀ j < p,∃ sp ∈ b,
  0<=sp.lo.eval k m ∧
  (sp.lo.eval k m).toNat<=j∧j < (sp.hi.eval k m).toNat ∧
  f j=sp.sl*(j:ℤ)+sp.off.eval k m
def _q (p:_A3) (f e:ℕ):Option (List _SP) :=
 if f=2 then
  if _a1 p 0 then
   let m:=_h1 p 0;let b:ℤ:=(((e/2)%2:ℕ):ℤ)
   if _a1 m b then
    let c:=_d6 (_h1 m b) (aC 1)
    some [
     ⟨aC 0,c,2,_y m (aC 1)⟩,
     ⟨c,m,2,_y (_t0 m) (aC 1)⟩,
     ⟨m,_y p c,2,_d6 (_t0 m) (aC 2)⟩,
     ⟨_y p c,p,2,_d6 (aSc (-3) m) (aC 2)⟩
    ]
   else none
  else none
 else if f=3 then
  let d:=_y p (aC 1)
  if _a1 d 0 then
   let m:=_h1 d 0;let e':=(e+11)%12;let b:ℤ:=(((e'/2)%2:ℕ):ℤ)
   if _a1 m b then
    let c:=_d6 (_h1 m b) (aC 1)
    some [
     ⟨aC 0,c,2,_y m (aC 1)⟩,
     ⟨c,m,2,_y (_t0 m) (aC 1)⟩,
     ⟨m,_y d c,2,_d6 (_t0 m) (aC 2)⟩,
     ⟨_y d c,d,2,_d6 (aSc (-3) m) (aC 2)⟩,
     ⟨d,p,0,d⟩
    ]
   else none
  else none
 else
  let b:=((f%2:ℕ):ℤ)
  if _a1 p b then
   let h:=_h1 p b
   some [
    ⟨aC 0,h,2,aC 1⟩,
    ⟨h,p,2,aSc (-2) h⟩
   ]
  else none
lemma _f4 {b:_A3} {f:ℕ} {k m:ℤ} {p:ℕ}
   (q:b.eval k m=(p:ℤ)) (hr6:p%6=2) (hr12:p%12=f) (h8:8<=p)
   (t:_a1 b 0=true)
   (r:_a1 (_h1 b 0) (((f/2)%2:ℕ):ℤ)=true) :
   let mA:=_h1 b 0;let g:=_d6 (_h1 mA (((f/2)%2:ℕ):ℤ)) (aC 1)
   _f2 [⟨aC 0,g,2,_y mA (aC 1)⟩,
         ⟨g,mA,2,_y (_t0 mA) (aC 1)⟩,
         ⟨mA,_y b g,2,_d6 (_t0 mA) (aC 2)⟩,
         ⟨_y b g,b,2,_d6 (aSc (-3) mA) (aC 2)⟩]
     k m p (fun j=>(_l p j:ℤ)):=by
 intro mA g j hj;have hmE:=_A3.f33 (k:=k) (m:=m) t;have n:=_A3.f33 (k:=k) (m:=m) r;have d:mA.eval k m=((p/2:ℕ):ℤ):=(by dsimp only[mA];omega);have l:(f/2)%2=(p/2)%2:=(by omega)
 have n':2*(_h1 mA (((f/2)%2:ℕ):ℤ)).eval k m+(((f/2)%2:ℕ):ℤ)=((p/2:ℕ):ℤ):=by
   rw[<- d];exact n
 have e:g.eval k m=(((p/2)/2+1:ℕ):ℤ):=by
   dsimp only[g];rw[_A3.f29,_A3.f28];have hrem:(((f/2)%2:ℕ):ℤ)=(((p/2)%2:ℕ):ℤ):=(by exact_mod_cast l);omega
 by_cases o:j < p/2/2+1
 . refine ⟨⟨aC 0,g,2,_y mA (aC 1)⟩,by simp,by simp[_A3.f28],?_,?_,?_⟩
   . simp[_A3.f28]
   . rw[e];omega
   . simp only[_l,_IP o,_A3.f30,_A3.f28,d];omega
 . by_cases s:j < p/2
   . refine ⟨⟨g,mA,2,_y (_t0 mA) (aC 1)⟩,by simp,by dsimp only;omega,?_,?_,?_⟩
     . rw[e];omega
     . rw[d];omega
     . simp only[_l,_IN o,_IP s,_A3.f30,_A3.f31,_A3.f28,d];omega
   . by_cases u:j < p-(p/2/2+1)
     . refine ⟨⟨mA,_y b g,2,_d6 (_t0 mA) (aC 2)⟩,by simp,by dsimp only;omega,?_,?_,?_⟩
       . rw[d];omega
       . rw[_A3.f30,q,e];omega
       . simp only[_l,_IN o,_IN s,_IP u,_A3.f29,_A3.f31,_A3.f28,d];omega
     . refine ⟨⟨_y b g,b,2,_d6 (aSc (-3) mA) (aC 2)⟩,by simp,?_,?_,?_,?_⟩
       . rw[_A3.f30,q,e];omega
       . rw[_A3.f30,q,e];omega
       . rw[q];omega
       . simp only[_l,_IN o,_IN s,_IN u,_A3.f29,_A3.f32,_A3.f28,d];omega
lemma _h2 {b:_A3} {v n:ℕ} {x:List _SP} {k m:ℤ} {p:ℕ}
   (t:b.eval k m=(p:ℤ)) (l:p%6=v) (f:(p%6=2∨p%6=3)->p%12=n)
   (v0:p%6=2->8<=p) (y:p%6=3->9<=p)
   (e:_q b v n=some x) :
   _f2 x k m p (fun j=>(_e p j:ℤ)):=by
 simp only[_q] at e;split_ifs at e with h2 hv1 hv2 h3 hv3 hv4 hvp
 . cases e
   intro j hj;have q:_e p j=_l p j:=(by simp[_e,l,h2]);rcases _f4 t (by omega) (f (Or.inl (by omega))) (v0 (by omega)) hv1 hv2 j hj with ⟨sp,hm,z,u,r,s⟩;exact ⟨sp,hm,z,u,r,by dsimp only;rw[q];exact s⟩
 . cases e
   intro j hj;have q:_e p j=_a3 p j:=(by simp[_e,l,h3]);have h9:9<=p:=y (by omega);have hr12_3:p%12=n:=f (Or.inr (by omega))
   by_cases g:j < p-1
   . have w:(_y b (aC 1)).eval k m=((p-1:ℕ):ℤ):=by
       rw[_A3.f30,_A3.f28,t];omega
     have l':(p-1)%6=2:=(by omega);have f':(p-1)%12=(n+11)%12:=(by omega);rcases _f4 w l' f' (by omega) hv3 hv4 j g with ⟨sp,o,z,u,r,s⟩;refine ⟨sp,?_,z,u,r,by dsimp only;rw[q,_a3,_IP g];exact s⟩;simp only[List.mem_cons,_MN,or_false] at o ⊢;rcases o with rfl | rfl | rfl | rfl<;>simp
   . refine ⟨⟨_y b (aC 1),b,0,_y b (aC 1)⟩,by simp,?_,?_,?_,?_⟩
     . rw[_A3.f30,_A3.f28,t];omega
     . rw[_A3.f30,_A3.f28,t];omega
     . rw[t];omega
     . dsimp only;rw[q,_a3,_IN g,_A3.f30,_A3.f28,t];omega
 . cases e
   intro j hj;have q:_e p j=_d3 p j:=(by simp[_e,l,h2,h3]);have hhE:=_A3.f33 (k:=k) (m:=m) hvp;have d:(_h1 b ((v%2:ℕ):ℤ)).eval k m=((p/2:ℕ):ℤ):=(by omega)
   by_cases g:j < p/2
   . refine ⟨⟨aC 0,_h1 b ((v%2:ℕ):ℤ),2,aC 1⟩,by simp,by simp[_A3.f28],?_,?_,?_⟩
     . simp[_A3.f28]
     . rw[d];omega
     . dsimp only;rw[q,_d3,_IP g,_A3.f28];omega
   . refine ⟨⟨_h1 b ((v%2:ℕ):ℤ),b,2,aSc (-2) (_h1 b ((v%2:ℕ):ℤ))⟩,by simp,?_,?_,?_,?_⟩
     . rw[d];omega
     . rw[d];omega
     . rw[t];omega
     . dsimp only;rw[q,_d3,_IN g,_A3.f32,d];omega
def _b2 (p:_A3) (f e:ℕ) (s:Fin 4):Option (List _SP) :=
 match _q p f e with
 | none=>none
 | some raw =>
  let d:=_y p (aC 1)
  match s.1 with
  | 0=>some raw
  | 1=>some (raw.map fun b=>⟨b.lo,b.hi,-b.sl,_y d b.off⟩)
  | 2=>some (raw.reverse.map fun b=>⟨_y p b.hi,_y p b.lo,-b.sl,_d6 (aSc b.sl d) b.off⟩)
  | _=>some (raw.reverse.map fun b=>⟨_y p b.hi,_y p b.lo,b.sl,_y d (_d6 (aSc b.sl d) b.off)⟩)
lemma _f0 {b:_A3} {r6 q:ℕ} {s:Fin 4} {v1:List _SP} {k m:ℤ} {p:ℕ}
  (o:b.eval k m=(p:ℤ)) (v3:p%6=r6) (v2:(p%6=2∨p%6=3)->p%12=q)
  (y:p%6=2->8<=p) (x:p%6=3->9<=p)
  (r:∀ raw,_q b r6 q=some raw->∀ sp ∈ raw,sp.hi.eval k m<=(p:ℤ))
  (d:_b2 b r6 q s=some v1) :
  _f2 v1 k m p (fun j=>(_i p s j:ℤ)):=by
 simp only[_b2] at d
 cases hraw:_q b r6 q with
 | none=>rw[hraw] at d;cases d
 | some raw =>
  rw[hraw] at d;have f:=_h2 o v3 v2 y x hraw;have v:=r raw hraw;rcases s with ⟨sv,hsv⟩
  match sv with
  | 0 =>
   cases d;exact f
  | 1 =>
   cases d;intro j t
   rcases f j t with ⟨sp,e,h0,v0,w,g⟩;dsimp only at g;have v4:=_k y x t
   refine ⟨⟨sp.lo,sp.hi,-sp.sl,_y (_y b (aC 1)) sp.off⟩,
     _MM.mpr ⟨sp,e,rfl⟩,h0,v0,w,?_⟩
   dsimp only;simp only[_i,_A3.f30,_A3.f28,o]
   have:((p-1 - _e p j:ℕ):ℤ)=(p:ℤ)-1 - (_e p j:ℤ):=by omega
   linarith
  | 2 =>
   cases d;intro j t
   have t':p-1 - j < p:=(by omega);rcases f (p-1 - j) t' with ⟨sp,e,h0,v0,w,g⟩;dsimp only at g;have u:=v sp e
   refine ⟨⟨_y b sp.hi,_y b sp.lo,-sp.sl,_d6 (aSc sp.sl (_y b (aC 1))) sp.off⟩,
     _MM.mpr ⟨sp,List.mem_reverse.mpr e,rfl⟩,?_,?_,?_,?_⟩
   . rw[_A3.f30,o];omega
   . rw[_A3.f30,o];omega
   . rw[_A3.f30,o];omega
   . dsimp only;simp only[_i,_A3.f29,_A3.f32,_A3.f30,_A3.f28,o];have l:((p-1 - j:ℕ):ℤ)=(p:ℤ)-1 - (j:ℤ):=(by omega);rw[l] at g;rw[g];ring
  | 3 =>
   cases d;intro j t
   have t':p-1 - j < p:=(by omega);rcases f (p-1 - j) t' with ⟨sp,e,h0,v0,w,g⟩;dsimp only at g;have u:=v sp e;have v4:=_k y x t'
   refine ⟨⟨_y b sp.hi,_y b sp.lo,sp.sl,_y (_y b (aC 1)) (_d6 (aSc sp.sl (_y b (aC 1))) sp.off)⟩,
     _MM.mpr ⟨sp,List.mem_reverse.mpr e,rfl⟩,?_,?_,?_,?_⟩
   . rw[_A3.f30,o];omega
   . rw[_A3.f30,o];omega
   . rw[_A3.f30,o];omega
   . dsimp only;simp only[_i,_A3.f29,_A3.f32,_A3.f30,_A3.f28,o];have l:((p-1 - j:ℕ):ℤ)=(p:ℤ)-1 - (j:ℤ):=(by omega);have z:((p-1 - _e p (p-1 - j):ℕ):ℤ)=(p:ℤ)-1 - (_e p (p-1 - j):ℤ):=(by omega);rw[l] at g;rw[z,g];ring
  | n+4=>omega
lemma _c8 {n:_A3} {s f:ℕ} {r:List _SP} {k m:ℤ} {p:ℕ}
   (q:n.eval k m=(p:ℤ)) (hr6:p%6=s) (_hr12:(p%6=2∨p%6=3)->p%12=f)
   (u:p%6=2->8<=p) (t:p%6=3->9<=p)
   (d:_q n s f=some r) :
   ∀ sp ∈ r,sp.hi.eval k m<=(p:ℤ):=by
 simp only[_q] at d;split_ifs at d with h2 hv1 hv2 h3 hv3 hv4 hvp
 . cases d
   have l:=_A3.f33 (k:=k) (m:=m) hv1;have o:=_A3.f33 (k:=k) (m:=m) hv2;have h8:8<=p:=u (by omega);have e:(0:ℤ)<=(((f/2)%2:ℕ):ℤ):=(by omega);have g:(((f/2)%2:ℕ):ℤ)<=1:=(by omega);intro sp b;simp only[List.mem_cons,_MN,or_false] at b;rcases b with rfl | rfl | rfl | rfl
   . dsimp only;simp only[_A3.f29,_A3.f28];omega
   . dsimp only;omega
   . dsimp only;simp only[_A3.f30,_A3.f29,_A3.f28,q];omega
   . dsimp only;omega
 . cases d
   have l:=_A3.f33 (k:=k) (m:=m) hv3;have o:=_A3.f33 (k:=k) (m:=m) hv4;have h9:9<=p:=t (by omega);have e:(0:ℤ)<=((((f+11)%12/2)%2:ℕ):ℤ):=(by omega);have g:((((f+11)%12/2)%2:ℕ):ℤ)<=1:=(by omega);intro sp b;simp only[List.mem_cons,_MN,or_false] at b;rcases b with rfl | rfl | rfl | rfl | rfl
   . dsimp only;simp only[_A3.f29,_A3.f28,_A3.f30,q] at l o ⊢;omega
   . dsimp only;simp only[_A3.f30,_A3.f28,q] at l ⊢;omega
   . dsimp only;simp only[_A3.f30,_A3.f29,_A3.f28,q] at l o ⊢;omega
   . dsimp only;simp only[_A3.f30,_A3.f28,q];omega
   . dsimp only;omega
 . cases d
   have hhE:=_A3.f33 (k:=k) (m:=m) hvp;have hrem_le:((s%2:ℕ):ℤ)<=1:=(by omega);intro sp b;simp only[List.mem_cons,_MN,or_false] at b;have e:(0:ℤ)<=((s%2:ℕ):ℤ):=(by omega);rcases b with rfl | rfl<;>(dsimp only;omega)
def _g4 (p L Mm1:_A3) (f37 f38 f39 f40 f41 f42 f43:ℤ) (b:_SP) :
  Option (List _SP) :=
 let l:=_y p (aC 1);let d:=_y l b.off
 if b.sl=0 then
  if d==aC 0 then some [⟨b.lo,b.hi,0,Mm1⟩]
  else if _p d 1 f37 f38 f39 f40 f41 f42 f43 ||
        _b9 d (-1) f37 f38 f39 f40 f41 f42 f43 then
   some [⟨b.lo,b.hi,0,_d6 L b.off⟩]
  else none
 else if decide (d.c0%b.sl=0)&&decide (d.c1%b.sl=0)&&decide (d.c2%b.sl=0) then
  let e:_A3:=⟨d.c0/b.sl,d.c1/b.sl,d.c2/b.sl⟩
  if _p (_y e b.lo) 0 f37 f38 f39 f40 f41 f42 f43 &&
    _p (_y b.hi e) 1 f37 f38 f39 f40 f41 f42 f43 then
   let g:=if _p (_y e b.lo) 1 f37 f38 f39 f40 f41 f42 f43
         then [⟨b.lo,e,b.sl,_d6 L b.off⟩]
         else if _b9 (_y e b.lo) 0 f37 f38 f39 f40 f41 f42 f43 then []
         else []
   let n:=[⟨e,_d6 e (aC 1),0,Mm1⟩]
   let f:=if _p (_y b.hi e) 2 f37 f38 f39 f40 f41 f42 f43
          then [⟨_d6 e (aC 1),b.hi,b.sl,_d6 L b.off⟩]
          else []
   if (_p (_y e b.lo) 1 f37 f38 f39 f40 f41 f42 f43 ||
       _b9 (_y e b.lo) 0 f37 f38 f39 f40 f41 f42 f43) &&
      (_p (_y b.hi e) 2 f37 f38 f39 f40 f41 f42 f43 ||
       _b9 (_y b.hi e) 1 f37 f38 f39 f40 f41 f42 f43) then
     some (g++n++f)
   else none
  else if _b9 (_y e b.lo) (-1) f37 f38 f39 f40 f41 f42 f43 ||
        _p (_y e b.hi) 0 f37 f38 f39 f40 f41 f42 f43 then
   some [⟨b.lo,b.hi,b.sl,_d6 L b.off⟩]
  else none
 else
  if (decide (b.sl%2=0)&&decide (d.c1%2=0)&&decide (d.c2%2=0)&&decide (d.c0%2≠0)) then
   some [⟨b.lo,b.hi,b.sl,_d6 L b.off⟩]
  else none
def _c3 {α β:Type*} (f:α->Option (List β)):List α->Option (List β)
 | []=>some []
 | a::as =>
  match f a,_c3 f as with
  | some xs,some ys=>some (xs++ys)
  | _,_=>none
def symBandAff (b f19:Bool) (g:Fin 3) (p:_A3) (f d:ℕ) (s:Fin 4)
  (L Mm1:_A3) (f37 f38 f39 f40 f41 f42 f43:ℤ):Option (List _SP) :=
 if !b then
  match g.1 with
  | 0=>some [⟨aC 0,p,1,L⟩]
  | 1=>some [⟨aC 0,p,-1,_d6 L (_y p (aC 1))⟩]
  | _ =>
   match _b2 p f d s with
   | none=>none
   | some qp=>some (qp.map fun e=>⟨e.lo,e.hi,e.sl,_d6 L e.off⟩)
 else
  match g.1 with
  | 0 =>
   if f19 then some [⟨aC 0,_y p (aC 1),1,L⟩,⟨_y p (aC 1),p,0,Mm1⟩]
   else some [⟨aC 0,aC 1,0,Mm1⟩,⟨aC 1,p,1,_y L (aC 1)⟩]
  | 1 =>
   if f19 then some [⟨aC 0,_y p (aC 1),-1,_d6 L (_y p (aC 2))⟩,⟨_y p (aC 1),p,0,Mm1⟩]
   else some [⟨aC 0,aC 1,0,Mm1⟩,⟨aC 1,p,-1,_d6 L (_y p (aC 1))⟩]
  | _ =>
   match _b2 p f d s with
   | none=>none
   | some qp=>_c3 (_g4 p L Mm1 f37 f38 f39 f40 f41 f42 f43) qp
def _j8 (f37 f38 f39 f40 f41 f42 f43:ℤ) (b d:_SP):Option (List _SP) :=
 let e:Option _A3 :=
  if b.lo==d.lo then some b.lo
  else if _f b.lo d.lo 0 f37 f38 f39 f40 f41 f42 f43 then some b.lo
  else if _f d.lo b.lo 0 f37 f38 f39 f40 f41 f42 f43 then some d.lo
  else none
 let f:Option _A3 :=
  if b.hi==d.hi then some b.hi
  else if _f d.hi b.hi 0 f37 f38 f39 f40 f41 f42 f43 then some b.hi
  else if _f b.hi d.hi 0 f37 f38 f39 f40 f41 f42 f43 then some d.hi
  else none
 match e,f with
 | some lo,some hi =>
  if _f lo hi 0 f37 f38 f39 f40 f41 f42 f43 then some []
  else some [⟨lo,hi,b.sl-d.sl,_y b.off d.off⟩]
 | _,_=>none
def _t1 (b d:List _SP) (f37 f38 f39 f40 f41 f42 f43:ℤ):Option (List _SP) :=
 _c3 (fun e=>_c3 (_j8 f37 f38 f39 f40 f41 f42 f43 e) d) b
lemma _g8 {α β:Type*} {f:α->Option (List β)} {l:List α} {d:List β}
  (h:_c3 f l=some d) {a:α} (q:a ∈ l) :
  ∃ xs,f a=some xs∧∀ b ∈ xs,b ∈ d:=by
 induction l generalizing d with
 | nil=>cases q
 | cons x xs ih =>
  simp only[_c3] at h
  cases hfx:f x with
  | none=>rw[hfx] at h;cases h
  | some ys =>
   rw[hfx] at h
   cases hfr:_c3 f xs with
   | none=>rw[hfr] at h;cases h
   | some zs =>
    rw[hfr] at h;cases h;rcases List.mem_cons.mp q with rfl | e
    . exact ⟨ys,hfx,fun b o=>List.mem_append_left zs o⟩
    . rcases ih hfr e with ⟨r,n,g⟩;exact ⟨r,n,fun b o=>List.mem_append_right ys (g b o)⟩
lemma _d5 {pa pb t:List _SP} {f37 f38 f39 f40 f41 f42 f43 k m:ℤ} {p:ℕ}
  {fa fb:ℕ->ℤ}
  (s:0 < f39) (v0:0 < f42)
  (hk:f37<=k) (v8:f38*k+f40<=f39*m) (v4:f42*m<=f41*k+f43)
  (v3:_f2 pa k m p fa) (v7:_f2 pb k m p fb)
  (x:_t1 pa pb f37 f38 f39 f40 f41 f42 f43=some t) :
  _f2 t k m p (fun j=>fa j-fb j):=by
 intro j hj;rcases v3 j hj with ⟨d,v5,w,q,o,u⟩;rcases v7 j hj with ⟨e,v2,v6,v1,v,z⟩;rcases _g8 x v5 with ⟨row,y,l⟩;rcases _g8 y v2 with ⟨cell,b,f⟩;simp only[_j8] at b
 generalize hL:(if (d.lo==e.lo)=true then some d.lo
  else if _f d.lo e.lo 0 f37 f38 f39 f40 f41 f42 f43=true then some d.lo
  else if _f e.lo d.lo 0 f37 f38 f39 f40 f41 f42 f43=true then some e.lo
  else none)=loOpt at b
 generalize hH:(if (d.hi==e.hi)=true then some d.hi
  else if _f e.hi d.hi 0 f37 f38 f39 f40 f41 f42 f43=true then some d.hi
  else if _f d.hi e.hi 0 f37 f38 f39 f40 f41 f42 f43=true then some e.hi
  else none)=hiOpt at b
 cases loOpt with
 | none=>cases b
 | some lo =>
  cases hiOpt with
  | none=>cases b
  | some hi =>
   have g:0<=lo.eval k m∧(lo.eval k m).toNat<=j:=by
     by_cases c0:(d.lo==e.lo)=true
     . rw[_IP c0] at hL;cases hL;exact ⟨w,q⟩
     . rw[_IN c0] at hL
       by_cases c1:_f d.lo e.lo 0 f37 f38 f39 f40 f41 f42 f43=true
       . rw[_IP c1] at hL;cases hL;exact ⟨w,q⟩
       . rw[_IN c1] at hL
         by_cases c2:_f e.lo d.lo 0 f37 f38 f39 f40 f41 f42 f43=true
         . rw[_IP c2] at hL;cases hL;exact ⟨v6,v1⟩
         . rw[_IN c2] at hL;cases hL
   have n:j < (hi.eval k m).toNat:=by
     by_cases c0:(d.hi==e.hi)=true
     . rw[_IP c0] at hH;cases hH;exact o
     . rw[_IN c0] at hH
       by_cases c1:_f e.hi d.hi 0 f37 f38 f39 f40 f41 f42 f43=true
       . rw[_IP c1] at hH;cases hH;exact o
       . rw[_IN c1] at hH
         by_cases c2:_f d.hi e.hi 0 f37 f38 f39 f40 f41 f42 f43=true
         . rw[_IP c2] at hH;cases hH;exact v
         . rw[_IN c2] at hH;cases hH
   by_cases r:_f lo hi 0 f37 f38 f39 f40 f41 f42 f43=true
   . exfalso;have hle:=_t s v0 hk v8 v4 r;omega
   . dsimp only at b;rw[_IN r] at b;cases b
     refine ⟨⟨lo,hi,d.sl-e.sl,_y d.off e.off⟩,
       l _ (f _ (by simp)),g.1,g.2,n,?_⟩
     dsimp only;rw[_A3.f30,u,z];ring
def _d (x1 y1 z1 x2 y2 z2:ℕ->ℕ) (b:Fin 6) (j:ℕ):ℤ :=
 match b.1 with
 | 0=>(y1 j:ℤ)-(x1 j:ℤ)
 | 1=>(z1 j:ℤ)-(y1 j:ℤ)
 | 2=>(x1 j:ℤ)-(z1 j:ℤ)
 | 3=>(y2 j:ℤ)-(x2 j:ℤ)
 | 4=>(z2 j:ℤ)-(y2 j:ℤ)
 | _=>(x2 j:ℤ)-(z2 j:ℤ)
structure RegCBase (ks_H:List ℕ) (p1 p2 L_H x0:ℕ) where
 x1:ℕ->ℕ
 y1:ℕ->ℕ
 z1:ℕ->ℕ
 x2:ℕ->ℕ
 y2:ℕ->ℕ
 z2:ℕ->ℕ
 hp1_ge:6<=p1
 hp2_ge:6<=p2
 hx0_even:x0%2=0
 hx0_ge:p1<=x0
 hx0_le:x0+p2<=3*p1+3*p2+ks_H.sum
 hLH_hi:L_H+ks_H.sum<=3*p1+3*p2+ks_H.sum
 hx2_eq:∀ r < p2,x2 r=x0+r
 hz2_eq:∀ r < p2,z2 r=3*p1+3*p2+ks_H.sum-1 - r
 reg:ℕ->Fin 7
 hreg_H :∀ u < ks_H.sum,reg (L_H+u)=0
 hx1_lt :∀ j < p1,x1 j < 3*p1+3*p2+ks_H.sum
 hx1_reg:∀ j < p1,reg (x1 j)=1
 hx1_inj:∀ j1 < p1,∀ j2 < p1,x1 j1=x1 j2->j1=j2
 hy1_lt :∀ j < p1,y1 j < 3*p1+3*p2+ks_H.sum
 hy1_reg:∀ j < p1,reg (y1 j)=2
 hy1_inj:∀ j1 < p1,∀ j2 < p1,y1 j1=y1 j2->j1=j2
 hz1_lt :∀ j < p1,z1 j < 3*p1+3*p2+ks_H.sum
 hz1_reg:∀ j < p1,reg (z1 j)=3
 hz1_inj:∀ j1 < p1,∀ j2 < p1,z1 j1=z1 j2->j1=j2
 hx2_lt :∀ r < p2,x2 r < 3*p1+3*p2+ks_H.sum
 hx2_reg:∀ r < p2,reg (x2 r)=4
 hy2_lt :∀ r < p2,y2 r < 3*p1+3*p2+ks_H.sum
 hy2_reg:∀ r < p2,reg (y2 r)=5
 hy2_inj:∀ r1 < p2,∀ r2 < p2,y2 r1=y2 r2->r1=r2
 hz2_lt :∀ r < p2,z2 r < 3*p1+3*p2+ks_H.sum
 hz2_reg:∀ r < p2,reg (z2 r)=6
 harc_abs:∀ (k:Fin 6) (j:ℕ),(k.1 < 3->j < p1)->(3<=k.1->j < p2) ->
  (ks_H.sum:ℤ)<=|_d x1 y1 z1 x2 y2 z2 k j|∧_d x1 y1 z1 x2 y2 z2 k j≠0
 harc_inj:∀ (k1 k2:Fin 6) (j1 j2:ℕ),
  (k1.1 < 3->j1 < p1)->(3<=k1.1->j1 < p2)->(k2.1 < 3->j2 < p1)->(3<=k2.1->j2 < p2) ->
  _d x1 y1 z1 x2 y2 z2 k1 j1=_d x1 y1 z1 x2 y2 z2 k2 j2->k1=k2∧j1=j2
 hneg_ge:∀ (k:Fin 6) (j:ℕ),k.1 < 5->(k.1 < 3->j < p1)->(3<=k.1->j < p2) ->
  -((3*p1+3*p2+ks_H.sum-1 - (p1+p2):ℕ):ℤ)<=_d x1 y1 z1 x2 y2 z2 k j
structure _RC where
 f84:ℕ
 f85:ℕ
 h:ℕ
 hs:ℕ
 s1:Fin 4
 s2:Fin 4
 step:ℕ:=6
def _RC.f1 (d:_RC) (l:ℕ):_A3 :=
 let e:_A3:=⟨d.f84,d.step,0⟩;let f:_A3:=⟨d.f85,d.step,0⟩;let g:_A3:=aC d.h;let b:=fun (x:_A3) (thr:ℕ)=>if d.hs<=thr then _d6 x g else x
 match l with
 | 0=>aC 0 | 1=>b e 1 | 2=>b (_d6 e f) 2
 | 3=>b (_d6 e (aSc 2 f)) 3 | 4=>b (_d6 (aSc 2 e) (aSc 2 f)) 4
 | _=>b (_d6 (aSc 3 e) (aSc 2 f)) 5
def _RC.f7 (b:_RC):Option (List (Fin 6 × _SP)):=do
 let f:_A3:=⟨b.f84,b.step,0⟩;let e:_A3:=⟨b.f85,b.step,0⟩;let d:=fun g l=>_t1 g l 0 0 1 0 0 1 0;let x1:=[⟨aC 0,f,1,b.f1 0⟩];let z1:=[⟨aC 0,f,-1,_d6 (b.f1 3) (_y f (aC 1))⟩];let qp1 <- _b2 f (b.f84%6) (b.f84%12) b.s1;let y1:=qp1.map fun q=>⟨q.lo,q.hi,q.sl,_d6 (b.f1 4) q.off⟩;let x2:=[⟨aC 0,e,1,b.f1 1⟩];let z2:=[⟨aC 0,e,-1,_d6 (b.f1 5) (_y e (aC 1))⟩];let qp2 <- _b2 e (b.f85%6) (b.f85%12) b.s2;let y2:=qp2.map fun q=>⟨q.lo,q.hi,q.sl,_d6 (b.f1 2) q.off⟩;let d0 <- d y1 x1;let d1 <- d z1 y1;let d2 <- d x1 z1;let d3 <- d y2 x2;let d4 <- d z2 y2;let d5 <- d x2 z2
 some (d0.map (0,·)++d1.map (1,·)++d2.map (2,·)++d3.map (3,·)++d4.map (4,·)++d5.map (5,·))
def _b (b:_RC):Bool :=
 let d :=
  decide (1<=b.hs)&&decide (b.hs<=5)&&decide (6<=b.f84)&&decide (6<=b.f85) &&
  (decide (b.step=0)||decide (b.step=6)) &&
  (decide (b.step=0)||(decide (b.f84%6≠2)&&decide (b.f84%6≠3)&&decide (b.f85%6≠2)&&decide (b.f85%6≠3))) &&
  (decide (b.f84%6≠2)||decide (8<=b.f84))&&(decide (b.f84%6≠3)||decide (9<=b.f84)) &&
  (decide (b.f85%6≠2)||decide (8<=b.f85))&&(decide (b.f85%6≠3)||decide (9<=b.f85)) &&
  decide ((if b.hs<=1 then b.f84+b.h else b.f84)%2=0)
 if d then match b.f7 with | some tpcs=>_e2 (tpcs.map Prod.snd) (aC b.h) 0 0 1 0 0 1 0 | none=>false
 else false
set_option maxHeartbeats 800000 in
lemma _e6 (d:_RC) (x:_b d=true)
  {l:List ℕ} (k6:l.sum=d.h) (k:ℕ) :
  let p1:=d.f84+d.step*k;let g:=d.f85+d.step*k;let L_H:=match d.hs with | 1=>p1 | 2=>p1+g | 3=>p1+2*g | 4=>2*p1+2*g | _=>3*p1+2*g;let x0:=if d.hs<=1 then p1+d.h else p1
  Nonempty (RegCBase l p1 g L_H x0):=by
 intro p1 g L_H x0;simp only[_b] at x
 generalize hpre_eq:(decide (1<=d.hs)&&decide (d.hs<=5)&&decide (6<=d.f84)&&decide (6<=d.f85) &&
  (decide (d.step=0)||decide (d.step=6)) &&
  (decide (d.step=0)||(decide (d.f84%6≠2)&&decide (d.f84%6≠3)&&decide (d.f85%6≠2)&&decide (d.f85%6≠3))) &&
  (decide (d.f84%6≠2)||decide (8<=d.f84))&&(decide (d.f84%6≠3)||decide (9<=d.f84)) &&
  (decide (d.f85%6≠2)||decide (8<=d.f85))&&(decide (d.f85%6≠3)||decide (9<=d.f85)) &&
  decide ((if d.hs<=1 then d.f84+d.h else d.f84)%2=0))=pre at x
 cases pre with
 | false=>simp at x
 | true =>
  simp only[↓reduceIte] at x;simp only[_A,_O,_D] at hpre_eq;rcases hpre_eq with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hhs1,j6⟩,hp10⟩,hp20⟩,u3⟩,u4⟩,z6⟩,q2⟩,z3⟩,z0⟩,z8⟩
  cases o:d.f7 with | none=>rw[o] at x;cases x | some tpcs =>
  rw[o] at x;let p5:=0;let v7:=p1+(if d.hs<=1 then d.h else 0);let w5:=p1+g+(if d.hs<=2 then d.h else 0);let w4:=p1+2*g+(if d.hs<=3 then d.h else 0);let w2:=2*p1+2*g+(if d.hs<=4 then d.h else 0);let w7:=3*p1+2*g+(if d.hs<=5 then d.h else 0);have v0:(⟨d.f84,d.step,0⟩:_A3).eval (k:ℤ) 0=(p1:ℤ):=(by simp only[_A3.eval,p1];push_cast;ring);have v3:(⟨d.f85,d.step,0⟩:_A3).eval (k:ℤ) 0=(g:ℤ):=(by simp only[_A3.eval,g];push_cast;ring);have hhA:(aC d.h).eval (k:ℤ) 0=(l.sum:ℤ):=(by simp only[_A3.f28,k6]);have k0:(d.f1 0).eval (k:ℤ) 0=(p5:ℤ):=(by simp[_RC.f1,_A3.f28,p5]);have j0:(d.f1 1).eval (k:ℤ) 0=(v7:ℤ):=(by simp only[_RC.f1,v7];split_ifs<;>simp only[_A3.f29,_A3.f28,v0]<;>omega);have j3:(d.f1 2).eval (k:ℤ) 0=(w5:ℤ):=(by simp only[_RC.f1,w5];split_ifs<;>simp only[_A3.f29,_A3.f28,v0,v3]<;>omega);have k3:(d.f1 3).eval (k:ℤ) 0=(w4:ℤ):=(by simp only[_RC.f1,w4];split_ifs<;>simp only[_A3.f29,_A3.f32,_A3.f28,v0,v3]<;>omega);have j8:(d.f1 4).eval (k:ℤ) 0=(w2:ℤ):=(by simp only[_RC.f1,w2];split_ifs<;>simp only[_A3.f29,_A3.f32,_A3.f28,v0,v3]<;>omega);have j5:(d.f1 5).eval (k:ℤ) 0=(w7:ℤ):=(by simp only[_RC.f1,w7,_IP j6,_A3.f29,_A3.f32,_A3.f28,v0,v3];omega);let x1:ℕ->ℕ:=fun j=>j;let y1:ℕ->ℕ:=fun j=>w2+_i p1 d.s1 j;let z1:ℕ->ℕ:=fun j=>w4+(p1-1 - j);let x2:ℕ->ℕ:=fun r=>v7+r;let y2:ℕ->ℕ:=fun r=>w5+_i g d.s2 r;let z2:ℕ->ℕ:=fun r=>w7+(g-1 - r);have u1:p1%6=d.f84%6:=(by rcases u3 with h | h<;>simp only[p1,h]<;>omega);have u0:g%6=d.f85%6:=(by rcases u3 with h | h<;>simp only[g,h]<;>omega)
  have w8:(p1%6=2∨p1%6=3)->p1%12=d.f84%12:=fun h23=>by rcases u4 with p4 | ⟨⟨⟨a,b⟩,_⟩,_⟩;simp[p1,p4];omega
  have w6:(g%6=2∨g%6=3)->g%12=d.f85%12:=fun h23=>by rcases u4 with p4 | ⟨⟨⟨_,_⟩,a⟩,b⟩;simp[g,p4];omega
  have y:p1%6=2->8<=p1:=fun h=>by rcases z6 with ha | hb<;>omega
  have v2:p1%6=3->9<=p1:=fun h=>by rcases q2 with ha | hb<;>omega
  have z:g%6=2->8<=g:=fun h=>by rcases z3 with ha | hb<;>omega
  have v1:g%6=3->9<=g:=fun h=>by rcases z0 with ha | hb<;>omega
  have w0:∀ j < p1,_i p1 d.s1 j < p1:=fun j hj=>_b3 d.s1 y v2 hj;have w1:∀ r < g,_i g d.s2 r < g:=fun r hr=>_b3 d.s2 z v1 hr
  have z4:∀ j1 < p1,∀ j2 < p1,_i p1 d.s1 j1=_i p1 d.s1 j2->j1=j2 :=
   fun j1 h1 j2 h2 he=>_b8 d.s1 y v2 h1 h2 he
  have q7:∀ r1 < g,∀ r2 < g,_i g d.s2 r1=_i g d.s2 r2->r1=r2 :=
   fun r1 h1 r2 h2 he=>_b8 d.s2 z v1 h1 h2 he
  let reg:ℕ->Fin 7:=fun v =>
   if v < p1 then 1 else if L_H<=v∧v < L_H+l.sum then 0
   else if v7<=v∧v < v7+g then 4 else if w5<=v∧v < w5+g then 5
   else if w4<=v∧v < w4+p1 then 3 else if w2<=v∧v < w2+p1 then 2 else 6
  simp only[_e2,_A,_AL] at x;have f:(0:ℤ) < 1:=(by omega);have u2:(0:ℤ)<=(k:ℤ):=(by omega);have v4:(0:ℤ)*(k:ℤ)+0<=1*(0:ℤ):=(by omega);have v6:(1:ℤ)*(0:ℤ)<=0*(k:ℤ)+0:=(by omega)
  have t:∀ tp ∈ tpcs,0<=tp.2.lo.eval (k:ℤ) 0∧1<=tp.2.hi.eval (k:ℤ) 0-tp.2.lo.eval (k:ℤ) 0 ∧
    (tp.2.f0.f35 (k:ℤ) 0).f22∧(tp.2.f0.f35 (k:ℤ) 0).f34 l.sum:=fun tp u5 =>
   _g2 f f u2 v4 v6 hhA (x.1 tp.2 (_MM.mpr ⟨tp,u5,rfl⟩))
  let e:List (Fin 6 × _AP2):=tpcs.map fun tp=>(tp.1,tp.2.f0.f35 (k:ℤ) 0)
  have u9:(e.map Prod.snd).Pairwise _AP2.f23:=by
   simpa[e,List.map_map,Function.comp_def] using _d1 f f u2 v4 v6
    (fun s hs=>by rcases _MM.mp hs with ⟨tp,u5,rfl⟩;exact ⟨(t tp u5).1,(t tp u5).2.1⟩) x.2
  simp only[_RC.f7,bind,Option.bind] at o;rcases Option.bind_eq_some_iff.mp o with ⟨qp1,vv0,o⟩;rcases Option.bind_eq_some_iff.mp o with ⟨qp2,p8,o⟩;rcases Option.bind_eq_some_iff.mp o with ⟨pd0,hd0,o⟩;rcases Option.bind_eq_some_iff.mp o with ⟨pd1,hd1,o⟩;rcases Option.bind_eq_some_iff.mp o with ⟨pd2,hd2,o⟩;rcases Option.bind_eq_some_iff.mp o with ⟨pd3,hd3,o⟩;rcases Option.bind_eq_some_iff.mp o with ⟨pd4,hd4,o⟩;rcases Option.bind_eq_some_iff.mp o with ⟨pd5,hd5,o⟩;have w:=Option.some.inj o;have y0:=_f0 v0 u1 w8 y v2 (fun raw hr=>_c8 v0 u1 w8 y v2 hr) vv0;have u8:=_f0 v3 u0 w6 z v1 (fun raw hr=>_c8 v3 u0 w6 z v1 hr) p8
  have q8:_f2 [⟨aC 0,⟨d.f84,d.step,0⟩,1,d.f1 0⟩] (k:ℤ) 0 p1 (fun j=>(x1 j:ℤ)):=fun j hj =>
   ⟨⟨aC 0,⟨d.f84,d.step,0⟩,1,d.f1 0⟩,by simp,by simp[_A3.f28],by simp[_A3.f28],by dsimp only;rw[v0];omega,by dsimp only;rw[k0];simp[x1,p5]⟩
  have q0:_f2 [⟨aC 0,⟨d.f84,d.step,0⟩,-1,_d6 (d.f1 3) (_y ⟨d.f84,d.step,0⟩ (aC 1))⟩] (k:ℤ) 0 p1 (fun j=>(z1 j:ℤ)):=fun j hj =>
   ⟨⟨aC 0,⟨d.f84,d.step,0⟩,-1,_d6 (d.f1 3) (_y ⟨d.f84,d.step,0⟩ (aC 1))⟩,by simp,by simp[_A3.f28],by simp[_A3.f28],by dsimp only;rw[v0];omega,by dsimp only;rw[_A3.f29,_A3.f30,_A3.f28,k3,v0];simp only[z1];omega⟩
  have q3:_f2 (qp1.map fun q=>⟨q.lo,q.hi,q.sl,_d6 (d.f1 4) q.off⟩) (k:ℤ) 0 p1 (fun j=>(y1 j:ℤ)):=fun j hj=>by
   rcases y0 j hj with ⟨q,p3,h0,q5,z5,y3⟩;exact ⟨_,_MM.mpr ⟨q,p3,rfl⟩,h0,q5,z5,by dsimp only at y3 ⊢;rw[_A3.f29,j8];simp only[y1];omega⟩
  have q4:_f2 [⟨aC 0,⟨d.f85,d.step,0⟩,1,d.f1 1⟩] (k:ℤ) 0 g (fun r=>(x2 r:ℤ)):=fun r hr =>
   ⟨⟨aC 0,⟨d.f85,d.step,0⟩,1,d.f1 1⟩,by simp,by simp[_A3.f28],by simp[_A3.f28],by dsimp only;rw[v3];omega,by dsimp only;rw[j0];simp only[x2];omega⟩
  have q9:_f2 [⟨aC 0,⟨d.f85,d.step,0⟩,-1,_d6 (d.f1 5) (_y ⟨d.f85,d.step,0⟩ (aC 1))⟩] (k:ℤ) 0 g (fun r=>(z2 r:ℤ)):=fun r hr =>
   ⟨⟨aC 0,⟨d.f85,d.step,0⟩,-1,_d6 (d.f1 5) (_y ⟨d.f85,d.step,0⟩ (aC 1))⟩,by simp,by simp[_A3.f28],by simp[_A3.f28],by dsimp only;rw[v3];omega,by dsimp only;rw[_A3.f29,_A3.f30,_A3.f28,j5,v3];simp only[z2];omega⟩
  have q6:_f2 (qp2.map fun q=>⟨q.lo,q.hi,q.sl,_d6 (d.f1 2) q.off⟩) (k:ℤ) 0 g (fun r=>(y2 r:ℤ)):=fun r hr=>by
   rcases u8 r hr with ⟨q,p3,h0,q5,z5,y3⟩;exact ⟨_,_MM.mpr ⟨q,p3,rfl⟩,h0,q5,z5,by dsimp only at y3 ⊢;rw[_A3.f29,j3];simp only[y2];omega⟩
  have v5:∀ (kd:Fin 6) (j:ℕ),(kd.1 < 3->j < p1)->(3<=kd.1->j < g) ->
    ∃ v8:Fin e.length,(e[v8]).1=kd∧(e[v8]).2.lo<=j∧j < (e[v8]).2.hi ∧
     _d x1 y1 z1 x2 y2 z2 kd j=(e[v8]).2.sl*(j:ℤ)+(e[v8]).2.off:=by
   have v9:∀ (kd:Fin 6) (sub:List _SP) (j:ℕ) (val:ℤ),(∀ s ∈ sub,(kd,s) ∈ tpcs) ->
     (∃ s ∈ sub,0<=s.lo.eval (k:ℤ) 0∧(s.lo.eval (k:ℤ) 0).toNat<=j∧j < (s.hi.eval (k:ℤ) 0).toNat∧val=s.sl*(j:ℤ)+s.off.eval (k:ℤ) 0) ->
     ∃ v8:Fin e.length,(e[v8]).1=kd∧(e[v8]).2.lo<=j∧j < (e[v8]).2.hi ∧
      val=(e[v8]).2.sl*(j:ℤ)+(e[v8]).2.off:=fun kd sub j val hsub ⟨s,hsm,h0,hjlo,hjhi,y3⟩=>by
    rcases List.mem_iff_getElem.mp (hsub s hsm) with ⟨i,k7,y6⟩;have p9:=t (kd,s) (hsub s hsm);have y5:=_SP.normSingleton_eval p9.1 p9.2.1 hjlo hjhi
    exact ⟨⟨i,by simp[e,k7]⟩,by simp[e,y6],by simp[e,y6,_SP.f35,y5.2.1,hjlo],
     by simp[e,y6,_SP.f35,y5.2.2,hjhi],by simp only[e,List.getElem_map,_G,y6,_SP.f35];rw[y3,y5.1]⟩
   intro ⟨kv,y4⟩ j w3 w9;dsimp only at w3 w9
   match kv with
   | 0=>exact v9 ⟨0,y4⟩ pd0 j _ (fun s hs=>by rw[<- w];simp[_MM.mpr ⟨s,hs,rfl⟩]) (_d5 f f u2 v4 v6 q3 q8 hd0 j (w3 (by omega)))
   | 1=>exact v9 ⟨1,y4⟩ pd1 j _ (fun s hs=>by rw[<- w];simp[_MM.mpr ⟨s,hs,rfl⟩]) (_d5 f f u2 v4 v6 q0 q3 hd1 j (w3 (by omega)))
   | 2=>exact v9 ⟨2,y4⟩ pd2 j _ (fun s hs=>by rw[<- w];simp[_MM.mpr ⟨s,hs,rfl⟩]) (_d5 f f u2 v4 v6 q8 q0 hd2 j (w3 (by omega)))
   | 3=>exact v9 ⟨3,y4⟩ pd3 j _ (fun s hs=>by rw[<- w];simp[_MM.mpr ⟨s,hs,rfl⟩]) (_d5 f f u2 v4 v6 q6 q4 hd3 j (w9 (by omega)))
   | 4=>exact v9 ⟨4,y4⟩ pd4 j _ (fun s hs=>by rw[<- w];simp[_MM.mpr ⟨s,hs,rfl⟩]) (_d5 f f u2 v4 v6 q9 q6 hd4 j (w9 (by omega)))
   | 5=>exact v9 ⟨5,y4⟩ pd5 j _ (fun s hs=>by rw[<- w];simp[_MM.mpr ⟨s,hs,rfl⟩]) (_d5 f f u2 v4 v6 q4 q9 hd5 j (w9 (by omega)))
   | n+6=>omega
  have k5:d.hs=1∨d.hs=2∨d.hs=3∨d.hs=4∨d.hs=5:=(by omega)
  have u6:∀ (kd:Fin 6) (j:ℕ),(kd.1 < 3->j < p1)->(3<=kd.1->j < g) ->
    (l.sum:ℤ)<=|_d x1 y1 z1 x2 y2 z2 kd j|∧_d x1 y1 z1 x2 y2 z2 kd j≠0:=by
   intro kd j w3 w9;rcases v5 kd j w3 w9 with ⟨v8,_,q5,z5,y3⟩;rcases _MM.mp (_GM v8.2) with ⟨tp,u5,q1⟩;rw[y3];exact _AP2.abs_ge_of_absGe (by simp only[_G];rw[<- _CA Prod.snd q1];exact (t tp u5).2.2.2) ⟨j,q5,z5,rfl⟩
  have u7:∀ (k1 k2:Fin 6) (j1 j2:ℕ),
    (k1.1 < 3->j1 < p1)->(3<=k1.1->j1 < g)->(k2.1 < 3->j2 < p1)->(3<=k2.1->j2 < g) ->
    _d x1 y1 z1 x2 y2 z2 k1 j1=_d x1 y1 z1 x2 y2 z2 k2 j2->k1=k2∧j1=j2:=by
   intro k1 k2 j1 j2 h11 h12 h21 h22 heq;rcases v5 k1 j1 h11 h12 with ⟨i1,hk1,j7,j4,p6⟩;rcases v5 k2 j2 h21 h22 with ⟨i2,hk2,k4,j9,p7⟩;have y7:(e[i1]).2.sl*(j1:ℤ)+(e[i1]).2.off=(e[i2]).2.sl*(j2:ℤ)+(e[i2]).2.off:=(by rw[<- p6,<- p7,heq]);have p0:=_c0 u9 ⟨j1,j7,j4,rfl⟩ ⟨j2,k4,j9,y7⟩;subst p0;rcases _MM.mp (_GM i1.2) with ⟨tp,u5,q1⟩;exact ⟨hk1.symm.trans hk2,_AP2.index_eq_of_eval_eq (by simp only[_G];rw[<- _CA Prod.snd q1];exact (t tp u5).2.2.1) j7 j4 k4 j9 y7⟩
  have z9:x0%2=0:=(by rcases u3 with h | h<;>(dsimp only[x0,p1];rw[h];split_ifs at z8 ⊢<;>omega))
  clear v5 q6 q9 q4 q3 q0 q8 u8 y0 w u9 e t v6 v4 u2 f x
   hhA j5 j8 k3 j3 j0 k0 v3 v0 w6 w8 u0 u1 v1 z v2 y
   z8 z0 z3 q2 z6 u4 u3
  have k8:6<=p1:=(by omega);have k9:6<=g:=(by omega)
  have hst_ord:p1<=v7∧v7+g<=w5∧w5+g<=w4∧w4+p1<=w2∧w2+p1<=w7∧w7+g=3*p1+3*g+l.sum:=by
   dsimp only[v7,w5,w4,w2,w7];split_ifs<;>omega
  have y8:p1<=L_H∧L_H+l.sum<=3*p1+3*g+l.sum ∧
    (L_H+l.sum<=v7∨v7+g<=L_H)∧(L_H+l.sum<=w5∨w5+g<=L_H) ∧
    (L_H+l.sum<=w4∨w4+p1<=L_H)∧(L_H+l.sum<=w2∨w2+p1<=L_H) ∧
    (L_H+l.sum<=w7∨w7+g<=L_H):=by
   dsimp only[L_H,v7,w5,w4,w2,w7];rcases k5 with h | h | h | h | h<;>(simp only[h,Nat.reduceLeDiff,↓reduceIte];omega)
  have z7:w7=3*p1+2*g+d.h:=(by dsimp only[w7];rw[_IP j6]);have y9:v7=x0:=(by dsimp only[v7,x0];split_ifs<;>omega)
  refine ⟨{
   x1:=x1,y1:=y1,z1:=z1,x2:=x2,y2:=y2,z2:=z2,
   hp1_ge:=k8,hp2_ge:=k9,hx0_even:=z9,
   hx0_ge:=by omega,hx0_le:=by omega,hLH_hi:=y8.2.1,
   hx2_eq:=fun r hr=>by dsimp only[x2];rw[y9],
   hz2_eq:=fun r hr=>by dsimp only[z2];rw[z7];omega,
   reg:=reg,
   hreg_H:=fun u hu=>by dsimp only[reg];rw[_IN (by omega),_IP (by omega)],
   hx1_lt:=fun j hj=>by dsimp only[x1];omega,
   hx1_reg:=fun j hj=>by dsimp only[reg,x1];rw[_IP hj],
   hx1_inj:=fun _ _ _ _ h=>h,
   hy1_lt:=fun j hj=>by have:=w0 j hj;dsimp only[y1];omega,
   hy1_reg:=fun j hj=>by have:=w0 j hj;dsimp only[reg,y1];rw[_IN (by omega),_IN (by omega),_IN (by omega),_IN (by omega),_IN (by omega),_IP (by omega)],
   hy1_inj:=fun j1 h1 j2 h2 he=>z4 j1 h1 j2 h2 (by dsimp only[y1] at he;omega),
   hz1_lt:=fun j hj=>by dsimp only[z1];omega,
   hz1_reg:=fun j hj=>by dsimp only[reg,z1];rw[_IN (by omega),_IN (by omega),_IN (by omega),_IN (by omega),_IP (by omega)],
   hz1_inj:=fun j1 h1 j2 h2 he=>by dsimp only[z1] at he;omega,
   hx2_lt:=fun r hr=>by dsimp only[x2];omega,
   hx2_reg:=fun r hr=>by dsimp only[reg,x2];rw[_IN (by omega),_IN (by omega),_IP (by omega)],
   hy2_lt:=fun r hr=>by have:=w1 r hr;dsimp only[y2];omega,
   hy2_reg:=fun r hr=>by have:=w1 r hr;dsimp only[reg,y2];rw[_IN (by omega),_IN (by omega),_IN (by omega),_IP (by omega)],
   hy2_inj:=fun r1 h1 r2 h2 he=>q7 r1 h1 r2 h2 (by dsimp only[y2] at he;omega),
   hz2_lt:=fun r hr=>by dsimp only[z2];omega,
   hz2_reg:=fun r hr=>by dsimp only[reg,z2];rw[_IN (by omega),_IN (by omega),_IN (by omega),_IN (by omega),_IN (by omega),_IN (by omega)],
   harc_abs:=u6,harc_inj:=u7,
   hneg_ge:=fun ⟨kv,y4⟩ j hlt5 w3 w9=>by
    dsimp only at hlt5 w3 w9
    match kv with
    | 0=>have:=w0 j (w3 (by omega));simp only[_d,x1,y1];omega
    | 1=>have:=w0 j (w3 (by omega));simp only[_d,y1,z1];omega
    | 2=>have:=w3 (by omega);simp only[_d,x1,z1];omega
    | 3=>have:=w1 j (w9 (by omega));simp only[_d,x2,y2];omega
    | 4=>have:=w1 j (w9 (by omega));simp only[_d,y2,z2];omega
    | n+5=>omega
  }⟩
lemma _c5 {b d:List ℕ} (h:b=d) (v:Vert b) :
  Equiv.cast (_CA Vert h) (next v)=next (Equiv.cast (_CA Vert h) v):=by
 subst h;rfl
lemma _f1 {b d:List ℕ} (h:b=d) (v:Vert b) :
  (Equiv.cast (_CA Vert h) v).1.1=v.1.1 ∧
  (Equiv.cast (_CA Vert h) v).2.1=v.2.1:=by
 subst h;exact ⟨rfl,rfl⟩
set_option maxHeartbeats 1200000 in
lemma RegCBase.f53 {v0:List ℕ} {p1 p2 L_H x0:ℕ}
  (B:RegCBase v0 p1 p2 L_H x0) (hG:_CG v0)
  (K s:ℕ) (hs_le:s<=p2) (d:Fin p2 ≃ Fin p2)
  (os:List ℕ) (v9:os.length=s)
  (j9:∀ i (hi:i < os.length),5<=os[i]'hi)
  (j0:os.sum=3*s+2*K)
  (w3:ℕ->ℕ->ℕ)
  (u8:∀ i (hi:i < s) p,p < os[i]'(by omega)->p≠2->p≠3->p≠4 ->
    w3 i p < K∨(3*p1+3*p2+v0.sum+K<=w3 i p∧w3 i p < 3*p1+3*p2+v0.sum+2*K))
  (z6:∀ i₁ (p0:i₁ < s) p₁,p₁ < os[i₁]'(by omega)->p₁≠2->p₁≠3->p₁≠4 ->
    ∀ i₂ (p5:i₂ < s) p₂,p₂ < os[i₂]'(by omega)->p₂≠2->p₂≠3->p₂≠4 ->
    w3 i₁ p₁=w3 i₂ p₂->i₁=i₂∧p₁=p₂)
  (v1 :
    let N0:=3*p1+3*p2+v0.sum
    let u0:=fun (i:ℕ) (hi:i < s) (p:ℕ) =>
      if p=2 then K+B.x2 (d ⟨i,by omega⟩).1
      else if p=3 then K+B.y2 (d ⟨i,by omega⟩).1
      else if p=4 then K+B.z2 (d ⟨i,by omega⟩).1
      else w3 i p
    let u4:=fun (i:ℕ) (hi:i < s) (p:ℕ) =>
      let L:=os[i]'(by omega)
      (u0 i hi ((p+1)%L):ℤ)-(u0 i hi p:ℤ)
    (∀ i₁ (p0:i₁ < s) p₁,p₁ < os[i₁]'(by omega)->p₁≠2->p₁≠3 ->
      ∀ i₂ (p5:i₂ < s) p₂,p₂ < os[i₂]'(by omega)->p₂≠2->p₂≠3 ->
      u4 i₁ p0 p₁=u4 i₂ p5 p₂->i₁=i₂∧p₁=p₂) ∧
    (∀ i (hi:i < s) p,p < os[i]'(by omega)->p≠2->p≠3 ->
      (u4 i hi p > (N0-1:ℕ) ∨
       u4 i hi p < -((N0-1 - (p1+p2):ℕ):ℤ)) ∧
      (∀ u (_hu:s<=u) (k0:u < p2),
        u4 i hi p≠(B.x2 (d ⟨u,k0⟩).1:ℤ)-(B.z2 (d ⟨u,k0⟩).1:ℤ)))) :
  let ks':=v0++List.replicate (p1+(p2-s)) 3++os;let y:=v0.length;let e:=p1+(p2-s)
  let o:Vert ks'->ℕ:=fun v =>
    if h1:v.1.1 < y then
      K+L_H+(hG.choose ⟨⟨v.1.1,h1⟩,⟨v.2.1,by
        have v6:=v.2.2;simp only[_G] at v6 ⊢
        have hL:ks'[v.1.1]'v.1.2=v0[v.1.1]'h1:=by
          simp only[ks'];rw[_GL (by simp;omega),_GL h1]
        omega⟩⟩:ℕ)
    else if h2:v.1.1 < y+e then
      let z5:=v.1.1-y
      if hidx:z5 < p1 then K+(if v.2.1=0 then B.x1 z5 else if v.2.1=1 then B.y1 z5 else B.z1 z5)
      else let r:=(d ⟨s+(z5-p1),by dsimp only[z5,e] at h2 hidx ⊢;omega⟩).1
        K+(if v.2.1=0 then B.x2 r else if v.2.1=1 then B.y2 r else B.z2 r)
    else
      let i:=v.1.1-(y+e)
      if v.2.1=2 then K+B.x2 (d ⟨i,by have:=v.1.2;simp[ks',v9] at this;omega⟩).1
      else if v.2.1=3 then K+B.y2 (d ⟨i,by have:=v.1.2;simp[ks',v9] at this;omega⟩).1
      else if v.2.1=4 then K+B.z2 (d ⟨i,by have:=v.1.2;simp[ks',v9] at this;omega⟩).1
      else w3 i v.2.1
  ∃ f:Vert ks' ≃ Fin ks'.sum,(∀ v,(f v:ℕ)=o v) ∧
    _IJ (fun v=>((f (next v):ℕ):ℤ)-(f v:ℕ)):=by
 intro ks' y e o;let fH:=hG.choose;have k3:=hG.choose_spec;let h:=v0.sum;let N0:=3*p1+3*p2+h;let M:=N0+2*K
 have vv4:ks'.sum=M:=by
  simp only[ks',M,N0,h,_SA,_SR,smul_eq_mul,j0];omega
 have hlen_ks':ks'.length=y+e+s:=by
  simp only[ks',y,e,_LA,_LR,v9]
 have w7:∀ c (hc:c < y),ks'[c]'(by omega)=v0[c]'hc:=fun c hc=>by
  simp only[ks'];rw[_GL (by simp;omega),_GL hc]
 have q9:∀ c (h1:¬ c < y) (h2:c < y+e),ks'[c]'(by omega)=3:=fun c h1 h2=>by
  simp only[ks'];rw[_GL (by simp;omega),_GR (by omega),_GE]
 have w0:∀ c (h2:¬ c < y+e) (hc:c < ks'.length),ks'[c]'hc=os[c-(y+e)]'(by omega):=fun c h2 hc=>by
  simp only[ks'];rw[_GR (by simp;omega)];congr 1;simp[y,e]
 have z4:∀ v:Vert ks',o v < M:=by
  intro v;have q8:=v.1.2;have v6:=v.2.2;dsimp only[o]
  by_cases h1:v.1.1 < y
  . rw[_DP h1];have y3:(fH ⟨⟨v.1.1,h1⟩,⟨v.2.1,by have hL:=w7 v.1.1 h1;simp only[_G] at v6 ⊢;omega⟩⟩:ℕ) < h:=(fH _).2
    have:=B.hLH_hi;omega
  . rw[_DN h1];by_cases h2:v.1.1 < y+e
    . rw[_DP h2];by_cases hp:v.1.1-y < p1
      . rw[_DP hp];split_ifs
        . have:=B.hx1_lt _ hp;omega
        . have:=B.hy1_lt _ hp;omega
        . have:=B.hz1_lt _ hp;omega
      . rw[_DN hp];have hr:=(d ⟨s+(v.1.1-y-p1),by omega⟩).2;split_ifs
        . have:=B.hx2_lt _ hr;omega
        . have:=B.hy2_lt _ hr;omega
        . have:=B.hz2_lt _ hr;omega
    . rw[_DN h2];have hi:v.1.1-(y+e) < s:=by omega
      have hr:=(d ⟨v.1.1-(y+e),by omega⟩).2
      have p7:v.2.1 < os[v.1.1-(y+e)]'(by omega):=by
        have:=w0 v.1.1 h2 q8;simp only[_G] at v6;omega
      split_ifs with p2' p3' p4'
      . have:=B.hx2_lt _ hr;omega
      . have:=B.hy2_lt _ hr;omega
      . have:=B.hz2_lt _ hr;omega
      . rcases u8 _ hi v.2.1 p7 p2' p3' p4' with y3 | ⟨_,y3⟩<;>omega
 let y6:ℕ->ℕ:=fun x=>if x < K∨N0+K<=x then 0 else 1+(B.reg (x-K)).1
 let z3:Vert ks'->ℕ:=fun v =>
  if v.1.1 < y then 1
  else if v.1.1 < y+e then
    if v.1.1-y < p1 then (if v.2.1=0 then 2 else if v.2.1=1 then 3 else 4)
    else (if v.2.1=0 then 5 else if v.2.1=1 then 6 else 7)
  else if v.2.1=2 then 5 else if v.2.1=3 then 6 else if v.2.1=4 then 7 else 0
 have z:∀ x,x < N0->y6 (K+x)=1+(B.reg x).1:=fun x hx=>by
  dsimp only[y6];rw[_IN (by omega),_SC]
 have j8:∀ v:Vert ks',y6 (o v)=z3 v:=by
  intro v;have q8:=v.1.2;have v6:=v.2.2;dsimp only[o,z3]
  by_cases h1:v.1.1 < y
  . rw[_DP h1,_IP h1];have hf:(fH ⟨⟨v.1.1,h1⟩,⟨v.2.1,by have hL:=w7 v.1.1 h1;simp only[_G] at v6 ⊢;omega⟩⟩:ℕ) < h:=(fH _).2
    have:=B.hLH_hi;rw[Nat.add_assoc,z _ (by omega),B.hreg_H _ hf];rfl
  . rw[_DN h1,_IN h1];by_cases h2:v.1.1 < y+e
    . rw[_DP h2,_IP h2];by_cases hp:v.1.1-y < p1
      . rw[_DP hp,_IP hp]
        by_cases q0:v.2.1=0
        . rw[_IP q0,_IP q0,z _ (B.hx1_lt _ hp),B.hx1_reg _ hp];rfl
        . rw[_IN q0,_IN q0];by_cases q1:v.2.1=1
          . rw[_IP q1,_IP q1,z _ (B.hy1_lt _ hp),B.hy1_reg _ hp];rfl
          . rw[_IN q1,_IN q1,z _ (B.hz1_lt _ hp),B.hz1_reg _ hp];rfl
      . rw[_DN hp,_IN hp];have hr:=(d ⟨s+(v.1.1-y-p1),by omega⟩).2
        by_cases q0:v.2.1=0
        . rw[_IP q0,_IP q0,z _ (B.hx2_lt _ hr),B.hx2_reg _ hr];rfl
        . rw[_IN q0,_IN q0];by_cases q1:v.2.1=1
          . rw[_IP q1,_IP q1,z _ (B.hy2_lt _ hr),B.hy2_reg _ hr];rfl
          . rw[_IN q1,_IN q1,z _ (B.hz2_lt _ hr),B.hz2_reg _ hr];rfl
    . rw[_DN h2,_IN h2];have hi:v.1.1-(y+e) < s:=by omega
      have hr:=(d ⟨v.1.1-(y+e),by omega⟩).2
      have p7:v.2.1 < os[v.1.1-(y+e)]'(by omega):=by
        have:=w0 v.1.1 h2 q8;simp only[_G] at v6;omega
      by_cases q2:v.2.1=2
      . rw[_IP q2,_IP q2,z _ (B.hx2_lt _ hr),B.hx2_reg _ hr];rfl
      . rw[_IN q2,_IN q2];by_cases q3:v.2.1=3
        . rw[_IP q3,_IP q3,z _ (B.hy2_lt _ hr),B.hy2_reg _ hr];rfl
        . rw[_IN q3,_IN q3];by_cases q4:v.2.1=4
          . rw[_IP q4,_IP q4,z _ (B.hz2_lt _ hr),B.hz2_reg _ hr];rfl
          . rw[_IN q4,_IN q4];dsimp only[y6];rcases u8 _ hi v.2.1 p7 q2 q3 q4 with y3 | ⟨hge,_⟩
            . rw[_IP (Or.inl y3)]
            . rw[_IP (Or.inr hge)]
 have y9:_IJ o:=by
  refine _r9 o z3 y6 j8 ?_;intro g l t q;have q8:=g.1.2;have v6:=l.1.2;have k5:=g.2.2;have j7:=l.2.2
  have n:∀ {a b:ℕ} (ha:a < p2) (hb:b < p2),
      (d ⟨a,ha⟩).1=(d ⟨b,hb⟩).1->a=b:=fun ha hb h =>
    _CA Fin.val (d.injective (Fin.ext h))
  dsimp only[z3] at t;dsimp only[o] at q
  by_cases h1:g.1.1 < y<;>by_cases k1:l.1.1 < y
  . rw[_DP h1,_DP k1] at q;let y0:Vert v0:=⟨⟨g.1.1,h1⟩,⟨g.2.1,by have hL:=w7 g.1.1 h1;simp only[_G] at k5 ⊢;omega⟩⟩;let y4:Vert v0:=⟨⟨l.1.1,k1⟩,⟨l.2.1,by have hL:=w7 l.1.1 k1;simp only[_G] at j7 ⊢;omega⟩⟩;change K+L_H+(fH y0:ℕ)=K+L_H+(fH y4:ℕ) at q;have hu:y0=y4:=fH.injective (Fin.ext (by omega));exact _s (_CA (fun x=>x.1.1) hu) (_CA (fun x=>x.2.1) hu)
  . rw[_IP h1,_IN k1] at t;split_ifs at t<;>omega
  . rw[_IN h1,_IP k1] at t;split_ifs at t<;>omega
  . rw[_DN h1,_DN k1] at q;rw[_IN h1,_IN k1] at t
    by_cases h2:g.1.1 < y+e<;>by_cases k2:l.1.1 < y+e
    . rw[_DP h2,_DP k2] at q;rw[_IP h2,_IP k2] at t;have hl1:=q9 g.1.1 h1 h2;have hl2:=q9 l.1.1 k1 k2;simp only[_G] at k5 j7
      by_cases v5':g.1.1-y < p1<;>by_cases v4':l.1.1-y < p1
      . rw[_DP v5',_DP v4'] at q;rw[_IP v5',_IP v4'] at t;split_ifs at q t<;>try omega
        . have:=B.hx1_inj _ v5' _ v4' (by omega);exact _s (by omega) (by omega)
        . have:=B.hy1_inj _ v5' _ v4' (by omega);exact _s (by omega) (by omega)
        . have:=B.hz1_inj _ v5' _ v4' (by omega);exact _s (by omega) (by omega)
      . rw[_IP v5',_IN v4'] at t;split_ifs at t<;>omega
      . rw[_IN v5',_IP v4'] at t;split_ifs at t<;>omega
      . rw[_DN v5',_DN v4'] at q;rw[_IN v5',_IN v4'] at t;have ha:s+(g.1.1-y-p1) < p2:=(by omega);have hb:s+(l.1.1-y-p1) < p2:=(by omega);have v8:=(d ⟨_,ha⟩).2;have v7:=(d ⟨_,hb⟩).2;split_ifs at q t<;>try omega
        . have:=B.hx2_eq _ v8;have:=B.hx2_eq _ v7;have:=n ha hb (by omega);exact _s (by omega) (by omega)
        . have:=B.hy2_inj _ v8 _ v7 (by omega);have:=n ha hb this;exact _s (by omega) (by omega)
        . have:=B.hz2_eq _ v8;have:=B.hz2_eq _ v7;have:=n ha hb (by omega);exact _s (by omega) (by omega)
    . rw[_DP h2,_DN k2] at q;rw[_IP h2,_IN k2] at t
      by_cases v5':g.1.1-y < p1
      . rw[_IP v5'] at t;split_ifs at t<;>omega
      . rw[_DN v5'] at q;rw[_IN v5'] at t;have ha:s+(g.1.1-y-p1) < p2:=(by omega);have hb:l.1.1-(y+e) < p2:=(by omega);have v8:=(d ⟨_,ha⟩).2;have v7:=(d ⟨_,hb⟩).2;split_ifs at q t<;>try omega
        . have:=B.hx2_eq _ v8;have:=B.hx2_eq _ v7;have:=n ha hb (by omega);omega
        . have:=B.hy2_inj _ v8 _ v7 (by omega);have:=n ha hb this;omega
        . have:=B.hz2_eq _ v8;have:=B.hz2_eq _ v7;have:=n ha hb (by omega);omega
    . rw[_DN h2,_DP k2] at q;rw[_IN h2,_IP k2] at t
      by_cases v4':l.1.1-y < p1
      . rw[_IP v4'] at t;split_ifs at t<;>omega
      . rw[_DN v4'] at q;rw[_IN v4'] at t;have ha:g.1.1-(y+e) < p2:=(by omega);have hb:s+(l.1.1-y-p1) < p2:=(by omega);have v8:=(d ⟨_,ha⟩).2;have v7:=(d ⟨_,hb⟩).2;split_ifs at q t<;>try omega
        . have:=B.hx2_eq _ v8;have:=B.hx2_eq _ v7;have:=n ha hb (by omega);omega
        . have:=B.hy2_inj _ v8 _ v7 (by omega);have:=n ha hb this;omega
        . have:=B.hz2_eq _ v8;have:=B.hz2_eq _ v7;have:=n ha hb (by omega);omega
    . rw[_DN h2,_DN k2] at q;rw[_IN h2,_IN k2] at t;have hi1:g.1.1-(y+e) < s:=(by omega);have hi2:l.1.1-(y+e) < s:=(by omega);have ha:g.1.1-(y+e) < p2:=(by omega);have hb:l.1.1-(y+e) < p2:=(by omega);have v8:=(d ⟨_,ha⟩).2;have v7:=(d ⟨_,hb⟩).2;have y5:g.2.1 < os[g.1.1-(y+e)]'(by omega):=(by have:=w0 g.1.1 h2 q8;simp only[_G] at k5;omega);have u9:l.2.1 < os[l.1.1-(y+e)]'(by omega):=(by have:=w0 l.1.1 k2 v6;simp only[_G] at j7;omega);split_ifs at q t<;>try omega
      . have:=B.hx2_eq _ v8;have:=B.hx2_eq _ v7;have:=n ha hb (by omega);exact _s (by omega) (by omega)
      . have:=B.hy2_inj _ v8 _ v7 (by omega);have:=n ha hb this;exact _s (by omega) (by omega)
      . have:=B.hz2_eq _ v8;have:=B.hz2_eq _ v7;have:=n ha hb (by omega);exact _s (by omega) (by omega)
      . have ⟨vv2,y8⟩:=z6 _ hi1 _ y5 (by omega) (by omega) (by omega) _ hi2 _ u9 (by omega) (by omega) (by omega) q;exact _s (by omega) y8
 have k9:∀ v:Vert ks',
    (∃ u:Vert v0,v.1.1=u.1.1∧v.2.1=u.2.1 ∧
      ((o (next v):ℕ):ℤ)-(o v:ℕ)=((fH (next u):ℕ):ℤ)-(fH u:ℕ)) ∨
    (∃ (kd:Fin 6) (j:ℕ),
      (kd.1 < 3->j < p1∧v.1.1=y+j∧v.2.1=kd.1) ∧
      (3<=kd.1->∃ u:Fin p2,j=(d u).1 ∧
        ((s<=u.1∧v.1.1=y+p1+(u.1-s)∧v.2.1=kd.1-3) ∨
         (u.1 < s∧kd.1 < 5∧v.1.1=y+e+u.1∧v.2.1=kd.1-1))) ∧
      ((o (next v):ℕ):ℤ)-(o v:ℕ)=_d B.x1 B.y1 B.z1 B.x2 B.y2 B.z2 kd j) ∨
    (∃ h2:¬ v.1.1 < y+e,v.2.1≠2∧v.2.1≠3 ∧
      let i:=v.1.1-(y+e);let hi:i < s:=(by have:=v.1.2;omega);let L:=os[i]'(by omega)
      let u0:=fun p=>if p=2 then K+B.x2 (d ⟨i,by omega⟩).1
        else if p=3 then K+B.y2 (d ⟨i,by omega⟩).1
        else if p=4 then K+B.z2 (d ⟨i,by omega⟩).1 else w3 i p
      v.2.1 < L∧((o (next v):ℕ):ℤ)-(o v:ℕ)=(u0 ((v.2.1+1)%L):ℤ)-(u0 v.2.1:ℤ)):=by
  intro v;have q8:=v.1.2;have v6:=v.2.2
  have u3:(next v).2.1=(v.2.1+1)%ks'[v.1.1]'v.1.2:=by
    dsimp only[next];rw[_j];simp only[_G] at v6 ⊢;split_ifs with y3
    . exact (Nat.mod_eq_of_lt y3).symm
    . have:v.2.1+1=ks'[v.1.1]'v.1.2:=by omega
      rw[this,Nat.mod_self]
  by_cases h1:v.1.1 < y
  . left;have hL:=w7 v.1.1 h1;simp only[_G] at v6;let u:Vert v0:=⟨⟨v.1.1,h1⟩,⟨v.2.1,by simp only[_G];omega⟩⟩;refine ⟨u,rfl,rfl,?_⟩
    have vv1:(next v).2.1=(next u).2.1:=by
      have k0:=u.2.2;simp only[_G] at k0;rw[u3,hL];dsimp only[next];rw[_j];simp only[_G];split_ifs with y3
      . exact Nat.mod_eq_of_lt y3
      . have:u.2.1+1=v0[u.1.1]'u.1.2:=by omega
        rw[show v.2.1=u.2.1 from rfl,this,Nat.mod_self]
    have hg1:o v=K+L_H+(fH u:ℕ):=(by dsimp only[o];rw[_DP h1])
    have hg2:o (next v)=K+L_H+(fH (next u):ℕ):=by
      dsimp only[o];rw[_DP (show (next v).1.1 < y from h1)]
      have v2:(⟨⟨(next v).1.1,h1⟩,⟨(next v).2.1,by
          have v6':=(next v).2.2;simp only[_G] at v6' ⊢;have hL':ks'[(next v).1.1]'(next v).1.2=v0[(next v).1.1]'h1:=w7 (next v).1.1 h1
          omega⟩⟩:Vert v0)=next u:=_s rfl vv1
      rw[v2]
    rw[hg1,hg2];push_cast;ring
  . by_cases h2:v.1.1 < y+e
    . right;left;have hL:=q9 v.1.1 h1 h2;simp only[_G] at v6;have hv2_3:v.2.1 < 3:=(by omega);have w6:(next v).1.1=v.1.1:=rfl;have w4:(next v).2.1=(v.2.1+1)%3:=(by rw[u3,hL])
      by_cases hp:v.1.1-y < p1
      . refine ⟨⟨v.2.1,by omega⟩,v.1.1-y,fun _=>⟨hp,by omega,rfl⟩,fun h=>by dsimp only at h;omega,?_⟩
        have hg:∀ w:Vert ks',w.1.1=v.1.1 ->
            o w=K+(if w.2.1=0 then B.x1 (v.1.1-y) else if w.2.1=1 then B.y1 (v.1.1-y) else B.z1 (v.1.1-y)):=fun w hw=>by
          dsimp only[o];rw[_DN (by omega),_DP (by omega),_DP (by omega),hw]
        rw[hg v rfl,hg (next v) w6,w4]
        have:v.2.1=0∨v.2.1=1∨v.2.1=2:=by omega
        rcases this with vp | vp | vp<;>simp[vp,_d]
      . let u:Fin p2:=⟨s+(v.1.1-y-p1),by omega⟩;refine ⟨⟨3+v.2.1,by omega⟩,(d u).1,fun h=>by dsimp only at h;omega,fun _=>⟨u,rfl,Or.inl ⟨by dsimp only[u];omega,by dsimp only[u];omega,by dsimp only;omega⟩⟩,?_⟩
        have hg:∀ w:Vert ks',w.1.1=v.1.1 ->
            o w=K+(if w.2.1=0 then B.x2 (d u).1 else if w.2.1=1 then B.y2 (d u).1 else B.z2 (d u).1):=fun w hw=>by
          dsimp only[o];rw[_DN (by omega),_DP (by omega),_DN (by omega)];simp only[hw,u]
        rw[hg v rfl,hg (next v) w6,w4]
        have:v.2.1=0∨v.2.1=1∨v.2.1=2:=by omega
        rcases this with vp | vp | vp<;>simp[vp,_d]
    . have hi:v.1.1-(y+e) < s:=(by omega);have hL:=w0 v.1.1 h2 q8;simp only[_G] at v6;have hL5:5<=os[v.1.1-(y+e)]'(by omega):=j9 _ (by omega);have w6:(next v).1.1=v.1.1:=rfl;have w4:(next v).2.1=(v.2.1+1)%os[v.1.1-(y+e)]'(by omega):=(by rw[u3,hL])
      have hg:∀ w:Vert ks',w.1.1=v.1.1 ->
          o w=(if w.2.1=2 then K+B.x2 (d ⟨v.1.1-(y+e),by omega⟩).1
            else if w.2.1=3 then K+B.y2 (d ⟨v.1.1-(y+e),by omega⟩).1
            else if w.2.1=4 then K+B.z2 (d ⟨v.1.1-(y+e),by omega⟩).1
            else w3 (v.1.1-(y+e)) w.2.1):=fun w hw=>by
        dsimp only[o];rw[_DN (by omega),_DN (by omega)];simp only[hw]
      by_cases vp2:v.2.1=2
      . right;left;let u:Fin p2:=⟨v.1.1-(y+e),by omega⟩;refine ⟨⟨3,by decide⟩,(d u).1,fun h=>by dsimp only at h;omega,fun _=>⟨u,rfl,Or.inr ⟨by dsimp only[u];omega,by decide,by dsimp only[u];omega,by dsimp only;omega⟩⟩,?_⟩;rw[hg v rfl,hg (next v) w6,w4,vp2,Nat.mod_eq_of_lt (by omega)];simp[_d,u]
      . by_cases vp3:v.2.1=3
        . right;left;let u:Fin p2:=⟨v.1.1-(y+e),by omega⟩;refine ⟨⟨4,by decide⟩,(d u).1,fun h=>by dsimp only at h;omega,fun _=>⟨u,rfl,Or.inr ⟨by dsimp only[u];omega,by decide,by dsimp only[u];omega,by dsimp only;omega⟩⟩,?_⟩;rw[hg v rfl,hg (next v) w6,w4,vp3,Nat.mod_eq_of_lt (by omega)];simp[_d,u]
        . right;right;refine ⟨h2,vp2,vp3,by omega,?_⟩;rw[hg v rfl,hg (next v) w6,w4]
 have q6:_IJ (fun v:Vert ks'=>((o (next v):ℕ):ℤ)-(o v:ℕ)):=by
  intro g l q;dsimp only[] at q
  have w9:∀ u:Vert v0,|((fH (next u):ℕ):ℤ)-(fH u:ℕ)| < (h:ℤ):=fun u=>by
    have h1:=(fH u).2;have h2:=(fH (next u)).2;rw[abs_lt];constructor<;>omega
  have v3:∀ (kd:Fin 6) (j:ℕ),(kd.1 < 3->j < p1)->(3<=kd.1->j < p2) ->
      (h:ℤ)<=|_d B.x1 B.y1 B.z1 B.x2 B.y2 B.z2 kd j| ∧
      _d B.x1 B.y1 B.z1 B.x2 B.y2 B.z2 kd j<=(N0-1:ℕ) ∧
      (kd.1 < 5->-((N0-1 - (p1+p2):ℕ):ℤ)<=_d B.x1 B.y1 B.z1 B.x2 B.y2 B.z2 kd j):=by
    intro kd j w1 w2;have ha:=B.harc_abs kd j w1 w2;refine ⟨ha.1,?_,fun h5=>B.hneg_ge kd j h5 w1 w2⟩;fin_cases kd<;>simp only[_d]
    . have:=B.hy1_lt j (w1 (by decide));omega
    . have:=B.hz1_lt j (w1 (by decide));omega
    . have:=B.hx1_lt j (w1 (by decide));omega
    . have:=B.hy2_lt j (w2 (by decide));omega
    . have:=B.hz2_lt j (w2 (by decide));omega
    . have:=B.hx2_lt j (w2 (by decide));omega
  rcases k9 g with ⟨y0,vv9,vv6,u5⟩ | ⟨w5,j1,k7,z8,u5⟩ | ⟨h1o,j4,j6,y5,u5⟩ <;>
  rcases k9 l with ⟨y4,vv3,vv8,u6⟩ | ⟨w8,j2,k8,k4,u6⟩ | ⟨h2o,j3,k6,u9,u6⟩
  . rw[u5,u6] at q;have hu:=k3 q;exact _s (by rw[vv9,vv3,hu]) (by rw[vv6,vv8,hu])
  . rw[u5,u6] at q;have w1:w8.1 < 3->j2 < p1:=fun h=>(k8 h).1
    have w2:3<=w8.1->j2 < p2:=fun h=>by rcases k4 h with ⟨u,rfl,_⟩;exact (d u).2
    have h1:=w9 y0;have h2:=(v3 w8 j2 w1 w2).1;rw[abs_lt] at h1;rw[le_abs] at h2;dsimp only[h] at h1 h2;omega
  . rw[u5,u6] at q;have h1:=w9 y0;have ho:=(v1.2 (l.1.1-(y+e)) (by have:=l.1.2;omega) l.2.1 u9 j3 k6).1;dsimp only[] at ho;rw[<- q] at ho;have v5:=B.hp1_ge;have v4:=B.hp2_ge;rw[abs_lt] at h1;dsimp only[N0,h] at h1 ho;rcases ho with ho | ho<;>omega
  . rw[u5,u6] at q;have w1:w5.1 < 3->j1 < p1:=fun h=>(k7 h).1
    have w2:3<=w5.1->j1 < p2:=fun h=>by rcases z8 h with ⟨u,rfl,_⟩;exact (d u).2
    have h2:=w9 y4;have h1:=(v3 w5 j1 w1 w2).1;rw[abs_lt] at h2;rw[le_abs] at h1;dsimp only[h] at h1 h2;omega
  . rw[u5,u6] at q;have z0:w5.1 < 3->j1 < p1:=fun h=>(k7 h).1
    have q5:3<=w5.1->j1 < p2:=fun h=>by rcases z8 h with ⟨u,rfl,_⟩;exact (d u).2
    have q7:w8.1 < 3->j2 < p1:=fun h=>(k8 h).1
    have y7:3<=w8.1->j2 < p2:=fun h=>by rcases k4 h with ⟨u,rfl,_⟩;exact (d u).2
    have ⟨vv0,vv7⟩:=B.harc_inj w5 w8 j1 j2 z0 q5 q7 y7 q;subst vv0;subst vv7
    by_cases h3:w5.1 < 3
    . have ⟨_,hc1,v5⟩:=k7 h3;have ⟨_,hc2,v4⟩:=k8 h3;exact _s (by omega) (by omega)
    . rcases z8 (by omega) with ⟨u1,hu1,hc1 | hc1⟩<;>rcases k4 (by omega) with ⟨u2,k0,hc2 | hc2⟩
      . have v2:u1=u2:=d.injective (Fin.ext (by omega));subst v2;exact _s (by omega) (by omega)
      . have v2:u1=u2:=d.injective (Fin.ext (by omega));subst v2;omega
      . have v2:u1=u2:=d.injective (Fin.ext (by omega));subst v2;omega
      . have v2:u1=u2:=d.injective (Fin.ext (by omega));subst v2;exact _s (by omega) (by omega)
  . rw[u5,u6] at q;have z0:w5.1 < 3->j1 < p1:=fun h=>(k7 h).1
    have q5:3<=w5.1->j1 < p2:=fun h=>by rcases z8 h with ⟨u,rfl,_⟩;exact (d u).2
    have hb:=v3 w5 j1 z0 q5;have ho:=v1.2 (l.1.1-(y+e)) (by have:=l.1.2;omega) l.2.1 u9 j3 k6;dsimp only[] at ho
    by_cases h5:w5.1 < 5
    . have z9:=hb.2.2 h5;have u7:=ho.1;rw[<- q] at u7;rcases u7 with u7 | u7<;>(dsimp only[N0,h] at hb z9 u7 ⊢;omega)
    . have j5:w5=⟨5,by decide⟩:=Fin.ext (by have:=w5.2;dsimp only;omega);rcases z8 (by omega) with ⟨u,rfl,⟨p8,_,_⟩ | ⟨_,vv5,_,_⟩⟩
      . have p6:=ho.2 u.1 p8 u.2;rw[j5] at q;simp only[_d] at q;exact absurd q.symm p6
      . omega
  . rw[u5,u6] at q;have h2:=w9 y4;have ho:=(v1.2 (g.1.1-(y+e)) (by have:=g.1.2;omega) g.2.1 y5 j4 j6).1;dsimp only[] at ho;rw[q] at ho;have v5:=B.hp1_ge;have v4:=B.hp2_ge;rw[abs_lt] at h2;dsimp only[N0,h] at h2 ho;rcases ho with ho | ho<;>omega
  . rw[u5,u6] at q;have q7:w8.1 < 3->j2 < p1:=fun h=>(k8 h).1
    have y7:3<=w8.1->j2 < p2:=fun h=>by rcases k4 h with ⟨u,rfl,_⟩;exact (d u).2
    have hb:=v3 w8 j2 q7 y7;have ho:=v1.2 (g.1.1-(y+e)) (by have:=g.1.2;omega) g.2.1 y5 j4 j6;dsimp only[] at ho
    by_cases h5:w8.1 < 5
    . have z9:=hb.2.2 h5;have u7:=ho.1;rw[q] at u7;rcases u7 with u7 | u7<;>(dsimp only[N0,h] at hb z9 u7 ⊢;omega)
    . have j5:w8=⟨5,by decide⟩:=Fin.ext (by have:=w8.2;dsimp only;omega);rcases k4 (by omega) with ⟨u,rfl,⟨p8,_,_⟩ | ⟨_,vv5,_,_⟩⟩
      . have p6:=ho.2 u.1 p8 u.2;rw[j5] at q;simp only[_d] at q;exact absurd q p6
      . omega
  . rw[u5,u6] at q
    have ⟨vv2,y8⟩:=v1.1 (g.1.1-(y+e)) (by have:=g.1.2;omega) g.2.1 y5 j4 j6
      (l.1.1-(y+e)) (by have:=l.1.2;omega) l.2.1 u9 j3 k6 q
    exact _s (by omega) y8
 let z7:Vert ks'->Fin ks'.sum:=fun v=>⟨o v,by rw[vv4];exact z4 v⟩;have p9:Fintype.card (Vert ks')=Fintype.card (Fin ks'.sum):=(by rw[_d0,Fintype.card_fin])
 refine ⟨Equiv.ofBijective z7 ((Fintype.bijective_iff_injective_and_card z7).mpr
  ⟨fun _ _ h=>y9 (_CA Fin.val h),p9⟩),fun v=>rfl,?_⟩
 intro g l he;exact q6 (by simpa[z7] using he)
def _h0 (e s q:ℕ) (hq:q<=s) (hs:s<=e):Fin e ≃ Fin e where
 toFun x :=
  if b:x.1 < s-q then ⟨q+x.1,by omega⟩
  else if d:x.1 < s then ⟨x.1-(s-q),by omega⟩
  else x
 invFun x :=
  if b:x.1 < q then ⟨s-q+x.1,by omega⟩
  else if d:x.1 < s then ⟨x.1-q,by omega⟩
  else x
 left_inv x:=by
  ext;by_cases b:x.1 < s-q
  . simp only[_DP b,_DN (by omega:¬ q+x.1 < q),_DP (by omega:q+x.1 < s)];omega
  . by_cases d:x.1 < s
    . simp only[_DN b,_DP d,_DP (by omega:x.1-(s-q) < q)];omega
    . simp only[_DN b,_DN (by omega:¬ x.1 < q),_DN (by omega:¬ x.1 < s)]
 right_inv x:=by
  ext;by_cases b:x.1 < q
  . simp only[_DP b,_DN (by omega:¬ s-q+x.1 < s-q),_DP (by omega:s-q+x.1 < s)];omega
  . by_cases d:x.1 < s
    . simp only[_DN b,_DP d,_DP (by omega:x.1-q < s-q)];omega
    . simp only[_DN b,_DN (by omega:¬ x.1 < s-q),_DN (by omega:¬ x.1 < s)]
lemma RegCBase.toGDL {b:List ℕ} {g e L_H n:ℕ}
  (B:RegCBase b g e L_H n) (o:_CG b) :
  _CG (b++List.replicate (g+e) 3):=by
 have ⟨f,_,d⟩:=B.f53 o 0 0 (Nat.zero_le _) (Equiv.refl _) [] rfl
  (fun _ h=>by simp at h) (by simp) (fun _ _=>0)
  (fun _ h=>by omega) (fun _ h=>by omega)
  ⟨fun _ h=>by omega,fun _ h=>by omega⟩
 have l:b++List.replicate (g+(e-0)) 3++[]=b++List.replicate (g+e) 3:=(by simp);rw[<- l];exact ⟨f,d⟩
set_option maxHeartbeats 2400000 in
lemma RegCBase.f54 {n:List ℕ} {p1 p2 L_H x0:ℕ}
   (B:RegCBase n p1 p2 L_H x0) (hG:_CG n)
   (s q:ℕ) (u1:q<=s) (v7:s<=p2) (Bo To:ℕ->ℕ)
   (d:∀ r < s,1<=Bo r∧Bo r<=s) (e:∀ r < s,1<=To r∧To r<=s)
   (w3:∀ y < s,∀ z < s,Bo y=Bo z->y=z)
   (v9:∀ y < s,∀ z < s,To y=To z->y=z)
   (u3:∀ r < q,Bo r=s-r∧To r=s-1 - r)
   (w5:∀ y < s,∀ z < s,Bo y+To y=Bo z+To z->y=z)
   (w0:∀ y < s,∀ z < s,(y:ℤ)-(Bo y:ℤ)=(z:ℤ)-(Bo z:ℤ)->y=z)
   (v8:∀ y < s,∀ z < s,(y:ℤ)-(To y:ℤ)=(z:ℤ)-(To z:ℤ)->y=z)
   (v2 :∀ y < s,∀ z < s,(y:ℤ)-(Bo y:ℤ)≠(x0:ℤ)+(z:ℤ)-(To z:ℤ))
   (v0 :∀ r < s,(x0:ℤ)+(r:ℤ)-(To r:ℤ) < ((p1+p2:ℕ):ℤ))
   (w9  :∀ r < s,(r:ℤ)-(To r:ℤ) < 2*(s:ℤ)) :
   _SU (n++List.replicate (p1+(p2-s)) 3++List.replicate (s-q) 5) (List.replicate q 5):=by
 let N0:=3*p1+3*p2+n.sum;let t:=_h0 p2 s q u1 v7;let o:ℕ->ℕ:=fun i=>if i < s-q then q+i else i-(s-q)
 have v3:∀ i (hi:i < s),(t ⟨i,by omega⟩).1=o i:=fun i hi=>by
   dsimp only[t,_h0,Equiv.coe_fn_mk,o]
   by_cases h1:i < s-q
   . rw[_DP h1,_IP h1]
   . rw[_DN h1,_DP hi,_IN h1]
 have b:∀ i < s,o i < s:=fun i hi=>by dsimp only[o];split_ifs<;>omega
 have l:∀ i1 < s,∀ i2 < s,o i1=o i2->i1=i2:=fun i1 h1 i2 h2 he=>by
   dsimp only[o] at he;split_ifs at he<;>omega
 have v5:∀ u (hu:s<=u) (v4:u < p2),(t ⟨u,v4⟩).1=u:=fun u hu v4=>by
   dsimp only[t,_h0,Equiv.coe_fn_mk];rw[_DN (by omega),_DN (by omega)]
 let os:=List.replicate (s-q) 5++List.replicate q 5;have v1:os=List.replicate s 5:=(by dsimp only[os];rw[<- List.replicate_add,show s-q+q=s by omega]);have v6:os.length=s:=(by rw[v1,_LR])
 have g:∀ i (hi:i < os.length),os[i]'hi=5:=fun i hi=>by simp[v1]
 let x:ℕ->ℕ->ℕ:=fun i p=>if p=0 then s-Bo (o i) else N0+s-1+To (o i);have w4:=B.hp1_ge;have w2:=B.hp2_ge;have hx0:=B.hx0_ge
 have ⟨f,w6,w7⟩:=B.f53 hG s s v7 t os v6
   (fun i hi=>by rw[g i hi]) (by rw[v1,_SR,smul_eq_mul];omega) x
   (fun i hi p hp p2' p3' p4'=>by
     rw[g i (by omega)] at hp;have:=d _ (b i hi);have:=e _ (b i hi)
     dsimp only[x];split_ifs<;>omega)
   (fun i1 h1 p1' w4' a1 b1 c1 i2 h2 p2' w2' a2 b2 c2 he=>by
     rw[g i1 (by omega)] at w4';rw[g i2 (by omega)] at w2'
     have:=d _ (b i1 h1);have:=e _ (b i1 h1)
     have:=d _ (b i2 h2);have:=e _ (b i2 h2)
     dsimp only[x] at he;split_ifs at he<;>try omega
     . exact ⟨l i1 h1 i2 h2 (w3 _ (b i1 h1) _ (b i2 h2) (by omega)),by omega⟩
     . exact ⟨l i1 h1 i2 h2 (v9 _ (b i1 h1) _ (b i2 h2) (by omega)),by omega⟩)
   (by
     have hd:∀ i (hi:i < s) p,p < os[i]'(by omega)->p≠2->p≠3 ->
         ((if (p+1)%os[i]'(by omega)=2 then s+B.x2 (t ⟨i,by omega⟩).1
          else if (p+1)%os[i]'(by omega)=3 then s+B.y2 (t ⟨i,by omega⟩).1
          else if (p+1)%os[i]'(by omega)=4 then s+B.z2 (t ⟨i,by omega⟩).1
          else x i ((p+1)%os[i]'(by omega)):ℕ):ℤ) -
         ((if p=2 then s+B.x2 (t ⟨i,by omega⟩).1
          else if p=3 then s+B.y2 (t ⟨i,by omega⟩).1
          else if p=4 then s+B.z2 (t ⟨i,by omega⟩).1 else x i p:ℕ):ℤ) =
         if p=0 then ((N0-1:ℕ):ℤ)+(Bo (o i):ℤ)+(To (o i):ℤ)
         else if p=1 then -((N0-1:ℕ):ℤ)+(x0:ℤ)+(o i:ℤ)-(To (o i):ℤ)
         else -((N0-1:ℕ):ℤ)+(o i:ℤ)-(Bo (o i):ℤ):=by
       intro i hi p hp p2' p3';rw[g i (by omega)] at hp ⊢;have hr:=b i hi;have u6:=v3 i hi;have hx:=B.hx2_eq (o i) (by omega);have hz:=B.hz2_eq (o i) (by omega)
       have:=d _ hr;have:=e _ hr
       have u2:p=0∨p=1∨p=4:=(by omega)
       rcases u2 with rfl | rfl | rfl <;>
         simp only[Nat.reduceAdd,Nat.reduceMod,Nat.reduceEqDiff,↓reduceIte,u6,x,hx,hz]<;>dsimp only[N0]<;>omega
     constructor
     . intro i1 h1 p1' w4' a1 b1 i2 h2 p2' w2' a2 b2 he;dsimp only[] at he;rw[hd i1 h1 p1' w4' a1 b1,hd i2 h2 p2' w2' a2 b2] at he;rw[g i1 (by omega)] at w4';rw[g i2 (by omega)] at w2';have y:=b i1 h1;have z:=b i2 h2
       have:=d _ y;have:=e _ y;have:=d _ z;have:=e _ z
       have h1_hi:=v0 _ y;have h2_hi:=v0 _ z;split_ifs at he<;>try omega
       . exact ⟨l i1 h1 i2 h2 (w5 _ y _ z (by omega)),by omega⟩
       . exact ⟨l i1 h1 i2 h2 (v8 _ y _ z (by omega)),by omega⟩
       . exact absurd (by omega) (v2 _ z _ y)
       . exact absurd (by omega) (v2 _ y _ z)
       . exact ⟨l i1 h1 i2 h2 (w0 _ y _ z (by omega)),by omega⟩
     . intro i hi p hp p2' p3';dsimp only[];rw[hd i hi p hp p2' p3'];rw[g i (by omega)] at hp;have hr:=b i hi
       have:=d _ hr;have:=e _ hr;have hhi:=v0 _ hr;have htu:=w9 _ hr
       constructor
       . split_ifs<;>dsimp only[N0]<;>omega
       . intro u hu v4;rw[v5 u hu v4,B.hx2_eq u v4,B.hz2_eq u v4];split_ifs<;>dsimp only[N0]<;>omega)
 have v:n++List.replicate (p1+(p2-s)) 3++os =
     (n++List.replicate (p1+(p2-s)) 3++List.replicate (s-q) 5)++List.replicate q 5:=by
   simp[os]
 have w1:((n++List.replicate (p1+(p2-s)) 3++List.replicate (s-q) 5)++List.replicate q 5).sum =
     N0+2*s:=by simp[N0,smul_eq_mul];omega
 let f':=Equiv.trans (Equiv.cast (_CA Vert v.symm))
   (Equiv.trans f (finCongr (_CA List.sum v)))
 refine ⟨fun i=>by simp,f',?_,?_⟩
 . intro v₁ v₂ he;dsimp only[f'] at he;simp only[Equiv.trans_apply,finCongr_apply,Fin.val_cast] at he;rw[_c5 v.symm,_c5 v.symm] at he;exact (Equiv.cast _).injective (w7 he)
 . intro j;have u0:j.1 < q:=(by simpa using j.2)
   have hv:∀ (p:ℕ) (hp:p < 2),
       (f' ⟨⟨(n++List.replicate (p1+(p2-s)) 3++List.replicate (s-q) 5).length+j.1,by simp;omega⟩,
           ⟨p,by rw[_G,_GR (Nat.le_add_right _ _)];simp only[_SC,_GE];omega⟩⟩:ℕ)=x (s-q+j.1) p:=by
     intro p hp;dsimp only[f'];simp only[Equiv.trans_apply,finCongr_apply,Fin.val_cast,w6]
     let w:=(Equiv.cast (_CA Vert v.symm)) ⟨⟨(n++List.replicate (p1+(p2-s)) 3++List.replicate (s-q) 5).length+j.1,by simp;omega⟩,
           ⟨p,by rw[_G,_GR (Nat.le_add_right _ _)];simp only[_SC,_GE];omega⟩⟩
     have ⟨hc,hp'⟩:=_f1 v.symm ⟨⟨(n++List.replicate (p1+(p2-s)) 3++List.replicate (s-q) 5).length+j.1,by simp;omega⟩,
           ⟨p,by rw[_G,_GR (Nat.le_add_right _ _)];simp only[_SC,_GE];omega⟩⟩
     change w.1.1=_ at hc;change w.2.1=p at hp';simp only[_LA,_LR] at hc
     change (if h1:w.1.1 < n.length then _ else if h2:w.1.1 < n.length+(p1+(p2-s)) then _
       else if w.2.1=2 then _ else if w.2.1=3 then _ else if w.2.1=4 then _ else x (w.1.1-(n.length+(p1+(p2-s)))) w.2.1)=_
     rw[_DN (by omega),_DN (by omega),hp',_IN (by omega),_IN (by omega),_IN (by omega),hc];congr 1;omega
   have w8:o (s-q+j.1)=j.1:=(by dsimp only[o];rw[_IN (by omega)];omega);have ⟨u4,u5⟩:=u3 j.1 u0;constructor
   . rw[hv 0 (by decide)];simp only[x,w8,u4,↓reduceIte];omega
   . rw[hv 1 (by decide),w1];simp only[x,w8,u5,Nat.reduceEqDiff,↓reduceIte];omega
set_option maxHeartbeats 2400000 in
lemma RegCBase.f55 {v0:List ℕ} {p1 p2 L_H x0:ℕ}
   (B:RegCBase v0 p1 p2 L_H x0) (hG:_CG v0) (q6:∀ L ∈ v0,2<=L)
   (s q:ℕ) (hq_pos:1<=q) (y7:q<=s) (u7:s<=p2) (z:Bool)
   (b:Fin p2 ≃ Fin p2) (Bo To:ℕ->ℕ)
   (l:∀ i < s,1<=Bo i∧Bo i<=s+q) (o:∀ i < s,1<=To i∧To i<=s+q)
   (v2:∀ i1 < s,∀ i2 < s,Bo i1=Bo i2->i1=i2)
   (v1:∀ i1 < s,∀ i2 < s,To i1=To i2->i1=i2)
   (v6 :∀ i < s,∀ j < q,Bo i≠(if z then s+q-1 - j else s+q-j))
   (v8 :∀ i < s,∀ j < q,To i≠(if z then s+q-j else s+q-1 - j))
   (u5:∀ i1 < s,∀ i2 < s,Bo i1+To i1=Bo i2+To i2->i1=i2)
   (v9:∀ i < s,∀ j < q,Bo i+To i≠2*(s+q)-1 - 2*j)
   (u4:∀ j1 < q,∀ j2 < q,
     To j1+(if z then s+q-1 - j1 else s+q-j1) =
     To j2+(if z then s+q-1 - j2 else s+q-j2)->j1=j2)
   (w7:∀ i1 (h1:i1 < s),∀ i2 (h2:i2 < s),
     ((b ⟨i1,by omega⟩).1:ℤ)-(Bo i1:ℤ)=((b ⟨i2,by omega⟩).1:ℤ)-(Bo i2:ℤ)->i1=i2)
   (w6:∀ i1 (h1:i1 < s),∀ i2 (h2:i2 < s),
     ((b ⟨i1,by omega⟩).1:ℤ)-((if i1 < q then (if z then s+q-i1 else s+q-1 - i1) else To i1:ℕ):ℤ) =
     ((b ⟨i2,by omega⟩).1:ℤ)-((if i2 < q then (if z then s+q-i2 else s+q-1 - i2) else To i2:ℕ):ℤ)->i1=i2)
   (w2:∀ j < q,∀ i (hi:i < s),
     -((To j+(if z then s+q-1 - j else s+q-j):ℕ):ℤ)≠((b ⟨i,by omega⟩).1:ℤ)-(Bo i:ℤ))
   (w5:∀ j < q,∀ i (hi:i < s),
     -((To j+(if z then s+q-1 - j else s+q-j):ℕ):ℤ) ≠
       (x0:ℤ)+((b ⟨i,by omega⟩).1:ℤ)-((if i < q then (if z then s+q-i else s+q-1 - i) else To i:ℕ):ℤ))
   (w3:∀ i1 (h1:i1 < s),∀ i2 (h2:i2 < s),
     ((b ⟨i1,by omega⟩).1:ℤ)-(Bo i1:ℤ) ≠
       (x0:ℤ)+((b ⟨i2,by omega⟩).1:ℤ)-((if i2 < q then (if z then s+q-i2 else s+q-1 - i2) else To i2:ℕ):ℤ))
   (w1:∀ i (hi:i < s),((b ⟨i,by omega⟩).1:ℤ)-(Bo i:ℤ) < ((p1+p2:ℕ):ℤ))
   (w0:∀ i (hi:i < s),
     (x0:ℤ)+((b ⟨i,by omega⟩).1:ℤ)-((if i < q then (if z then s+q-i else s+q-1 - i) else To i:ℕ):ℤ) < ((p1+p2:ℕ):ℤ))
   (u8 :∀ i (hi:i < s),∀ u (_hu:s<=u) (r:u < p2),
     ((b ⟨i,by omega⟩).1:ℤ)-(Bo i:ℤ)≠(x0:ℤ)+2*((b ⟨u,r⟩).1:ℤ))
   (u6 :∀ i (hi:i < s),∀ u (_hu:s<=u) (r:u < p2),
     ((b ⟨i,by omega⟩).1:ℤ)-((if i < q then (if z then s+q-i else s+q-1 - i) else To i:ℕ):ℤ) ≠
       2*((b ⟨u,r⟩).1:ℤ)) :
   _SU (v0++List.replicate (p1+(p2-s)) 3++List.replicate (s-q) 5) (List.replicate q 7):=by
 let N0:=3*p1+3*p2+v0.sum;let K:=s+q;let b':=(_h0 p2 s q y7 u7).trans b;let g:ℕ->ℕ:=fun i=>if i < s-q then q+i else i-(s-q)
 have n:∀ i < s,g i < s:=fun i hi=>by dsimp only[g];split_ifs<;>omega
 have y:∀ i1 < s,∀ i2 < s,g i1=g i2->i1=i2:=fun i1 h1 i2 h2 e=>by
   dsimp only[g] at e;split_ifs at e<;>omega
 have v5:∀ i (hi:i < s),(b' ⟨i,by omega⟩).1=(b ⟨g i,by have:=n i hi;omega⟩).1:=fun i hi=>by
   have z4:_h0 p2 s q y7 u7 ⟨i,by omega⟩=⟨g i,by have:=n i hi;omega⟩:=by
     ext;dsimp only[_h0,Equiv.coe_fn_mk,g]
     by_cases h1:i < s-q
     . rw[_DP h1,_IP h1]
     . rw[_DN h1,_DP hi,_IN h1]
   simp only[b',Equiv.trans_apply,z4]
 have t:∀ u (hu:s<=u) (r:u < p2),(b' ⟨u,r⟩).1=(b ⟨u,r⟩).1:=fun u hu r=>by
   dsimp only[b',Equiv.trans_apply,_h0,Equiv.coe_fn_mk];rw[_DN (by omega),_DN (by omega)]
 let os:=List.replicate (s-q) 5++List.replicate q 7;have y4:os.length=s:=(by simp[os];omega)
 have v4:∀ i (hi:i < os.length),os[i]'hi=if i < s-q then 5 else 7:=fun i hi=>by
   dsimp only[os];split_ifs with h
   . rw[_GL (by simp;omega),_GE]
   . rw[_GR (by simp;omega),_GE]
 let b2:ℕ->ℕ:=fun j=>if z then K-1 - j else K-j;let t2:ℕ->ℕ:=fun j=>if z then K-j else K-1 - j
 let x:ℕ->ℕ->ℕ:=fun i p =>
   if i < s-q then
     if p=0 then K-Bo (g i) else N0+K-1+To (g i)
   else
     let j:=i-(s-q)
     if p=0 then K-b2 j else if p=1 then N0+K-1+t2 j
     else if p=5 then K-Bo j else N0+K-1+To j
 have u3:=B.hp1_ge;have u1:=B.hp2_ge;have hx0:=B.hx0_ge
 have ⟨f,q0,q5⟩:=B.f53 hG K s u7 b' os y4
   (fun i hi=>by rw[v4 i hi];split_ifs<;>omega)
   (by simp[os,K,smul_eq_mul];omega) x
   (fun i hi p hp p2' p3' p4'=>by
     rw[v4 i (by omega)] at hp;have:=l _ (n i hi);have:=o _ (n i hi)
     by_cases fi:i < s-q
     . dsimp only[x];rw[_IP fi];split_ifs<;>dsimp only[N0,K]<;>omega
     . have hj:i-(s-q) < q:=(by omega)
       have:=l _ (by omega:i-(s-q) < s);have:=o _ (by omega:i-(s-q) < s)
       dsimp only[x,b2,t2];rw[_IN fi];split_ifs<;>dsimp only[N0,K]<;>omega)
   (fun i1 h1 p1' u3' a1 b1 c1 i2 h2 p2' u1' a2 b2' c2 e=>by
     clear B hG q6 v5 t b' b u5 v9 u4 w7 w6 w2 w5 w3 w1 w0 u8 u6;rw[v4 i1 (by omega)] at u3';rw[v4 i2 (by omega)] at u1';have o1:=n i1 h1;have o2:=n i2 h2
     have:=l _ o1;have:=o _ o1;have:=l _ o2;have:=o _ o2
     dsimp only[x] at e
     by_cases f1:i1 < s-q<;>by_cases f2:i2 < s-q
     . rw[_IP f1] at e u3';rw[_IP f2] at e u1';split_ifs at e<;>try (dsimp only[N0,K] at e;omega)
       . exact ⟨y i1 h1 i2 h2 (v2 _ o1 _ o2 (by omega)),by omega⟩
       . exact ⟨y i1 h1 i2 h2 (v1 _ o1 _ o2 (by omega)),by omega⟩
     . rw[_IP f1] at e u3';rw[_IN f2] at e u1';have j2:i2-(s-q) < q:=(by omega)
       have:=l _ (by omega:i2-(s-q) < s);have:=o _ (by omega:i2-(s-q) < s)
       have z0:1<=b2 (i2-(s-q))∧b2 (i2-(s-q))<=K:=(by dsimp only[b2,K];split_ifs<;>omega);have y0:1<=t2 (i2-(s-q))∧t2 (i2-(s-q))<=K:=(by dsimp only[t2,K];split_ifs<;>omega);have w9:p1'=0∨p1'=1:=(by omega);have u2:p2'=0∨p2'=1∨p2'=5∨p2'=6:=(by omega)
       rcases w9 with rfl | rfl<;>rcases u2 with rfl | rfl | rfl | rfl <;>
         simp only[Nat.reduceEqDiff,↓reduceIte] at e
       . exact absurd (by dsimp only[b2,K] at e ⊢;split_ifs at e ⊢<;>omega) (v6 _ o1 _ j2)
       . dsimp only[N0,K] at e;omega
       . have z6:=v2 (g i1) o1 (i2-(s-q)) (by omega) (by dsimp only[K] at e;omega)
         have:g i1=q+i1:=by simp[g,f1]
         omega
       . dsimp only[N0,K] at e;omega
       . dsimp only[N0,K] at e;omega
       . exact absurd (by dsimp only[t2,N0,K] at e ⊢;split_ifs at e ⊢<;>omega) (v8 _ o1 _ j2)
       . dsimp only[N0,K] at e;omega
       . have z3:=v1 (g i1) o1 (i2-(s-q)) (by omega) (by dsimp only[N0,K] at e;omega)
         have:g i1=q+i1:=by simp[g,f1]
         omega
     . rw[_IN f1] at e u3';rw[_IP f2] at e u1';have j1:i1-(s-q) < q:=(by omega)
       have:=l _ (by omega:i1-(s-q) < s);have:=o _ (by omega:i1-(s-q) < s)
       have q9:1<=b2 (i1-(s-q))∧b2 (i1-(s-q))<=K:=(by dsimp only[b2,K];split_ifs<;>omega);have y3:1<=t2 (i1-(s-q))∧t2 (i1-(s-q))<=K:=(by dsimp only[t2,K];split_ifs<;>omega);have w9:p1'=0∨p1'=1∨p1'=5∨p1'=6:=(by omega);have u2:p2'=0∨p2'=1:=(by omega)
       rcases w9 with rfl | rfl | rfl | rfl<;>rcases u2 with rfl | rfl <;>
         simp only[Nat.reduceEqDiff,↓reduceIte] at e
       . exact absurd (by dsimp only[b2,K] at e ⊢;split_ifs at e ⊢<;>omega) (v6 _ o2 _ j1)
       . dsimp only[N0,K] at e;omega
       . dsimp only[N0,K] at e;omega
       . exact absurd (by dsimp only[t2,N0,K] at e ⊢;split_ifs at e ⊢<;>omega) (v8 _ o2 _ j1)
       . have z6:=v2 (i1-(s-q)) (by omega) (g i2) o2 (by dsimp only[K] at e;omega)
         have:g i2=q+i2:=by simp[g,f2]
         omega
       . dsimp only[N0,K] at e;omega
       . dsimp only[N0,K] at e;omega
       . have z3:=v1 (i1-(s-q)) (by omega) (g i2) o2 (by dsimp only[N0,K] at e;omega)
         have:g i2=q+i2:=by simp[g,f2]
         omega
     . rw[_IN f1] at e u3';rw[_IN f2] at e u1';have j1:i1-(s-q) < q:=(by omega);have j2:i2-(s-q) < q:=(by omega)
       have:=l _ (by omega:i1-(s-q) < s);have:=o _ (by omega:i1-(s-q) < s)
       have:=l _ (by omega:i2-(s-q) < s);have:=o _ (by omega:i2-(s-q) < s)
       have q9:1<=b2 (i1-(s-q))∧b2 (i1-(s-q))<=K:=(by dsimp only[b2,K];split_ifs<;>omega);have y3:1<=t2 (i1-(s-q))∧t2 (i1-(s-q))<=K:=(by dsimp only[t2,K];split_ifs<;>omega);have z0:1<=b2 (i2-(s-q))∧b2 (i2-(s-q))<=K:=(by dsimp only[b2,K];split_ifs<;>omega);have y0:1<=t2 (i2-(s-q))∧t2 (i2-(s-q))<=K:=(by dsimp only[t2,K];split_ifs<;>omega);have w9:p1'=0∨p1'=1∨p1'=5∨p1'=6:=(by omega);have u2:p2'=0∨p2'=1∨p2'=5∨p2'=6:=(by omega)
       rcases w9 with rfl | rfl | rfl | rfl<;>rcases u2 with rfl | rfl | rfl | rfl <;>
         simp only[Nat.reduceEqDiff,↓reduceIte] at e
       . exact ⟨by dsimp only[b2,K] at e;split_ifs at e<;>omega,rfl⟩
       . dsimp only[N0,K] at e;omega
       . exact absurd (by dsimp only[b2,K] at e ⊢;split_ifs at e ⊢<;>omega) (v6 (i2-(s-q)) (by omega) _ j1)
       . dsimp only[N0,K] at e;omega
       . dsimp only[N0,K] at e;omega
       . exact ⟨by dsimp only[t2,N0,K] at e;split_ifs at e<;>omega,rfl⟩
       . dsimp only[N0,K] at e;omega
       . exact absurd (by dsimp only[t2,N0,K] at e ⊢;split_ifs at e ⊢<;>omega) (v8 (i2-(s-q)) (by omega) _ j1)
       . exact absurd (by dsimp only[b2,K] at e ⊢;split_ifs at e ⊢<;>omega) (v6 (i1-(s-q)) (by omega) _ j2)
       . dsimp only[N0,K] at e;omega
       . exact ⟨by have:=v2 (i1-(s-q)) (by omega) (i2-(s-q)) (by omega) (by dsimp only[K] at e;omega);omega,rfl⟩
       . dsimp only[N0,K] at e;omega
       . dsimp only[N0,K] at e;omega
       . exact absurd (by dsimp only[t2,N0,K] at e ⊢;split_ifs at e ⊢<;>omega) (v8 (i1-(s-q)) (by omega) _ j2)
       . dsimp only[N0,K] at e;omega
       . exact ⟨by have:=v1 (i1-(s-q)) (by omega) (i2-(s-q)) (by omega) (by dsimp only[N0,K] at e;omega);omega,rfl⟩)
   (by
     have u9:∀ i (hi:i < s) p,p < os[i]'(by omega)->p≠2->p≠3 ->
         let y5:=fun p'=>if p'=2 then K+B.x2 (b' ⟨i,by omega⟩).1
           else if p'=3 then K+B.y2 (b' ⟨i,by omega⟩).1
           else if p'=4 then K+B.z2 (b' ⟨i,by omega⟩).1 else x i p'
         let d:=(y5 ((p+1)%os[i]'(by omega)):ℤ)-(y5 p:ℤ);let oi:=g i;have q8:oi < s:=n i hi;let rv:=(b ⟨oi,by omega⟩).1
         (¬ i < s-q∧p=0∧d=((N0-1:ℕ):ℤ)+(2*K-1 - 2*(i-(s-q)):ℕ)) ∨
         (((i < s-q∧p=0)∨(¬ i < s-q∧p=5))∧d=((N0-1:ℕ):ℤ)+(Bo oi:ℤ)+(To oi:ℤ)) ∨
         (¬ i < s-q∧p=6∧d=-((N0-1:ℕ):ℤ)-((To (i-(s-q))+b2 (i-(s-q)):ℕ):ℤ)) ∨
         (p=4∧d=-((N0-1:ℕ):ℤ)+(rv:ℤ)-(Bo oi:ℤ)) ∨
         (p=1∧d=-((N0-1:ℕ):ℤ)+(x0:ℤ)+(rv:ℤ)-((if oi < q then t2 oi else To oi:ℕ):ℤ)):=by
       intro i hi p hp p2' p3';rw[v4 i (by omega)] at hp ⊢;have q8:=n i hi;have q4:=v5 i hi;have y8:=(b ⟨g i,by omega⟩).2;have hx:=B.hx2_eq _ y8;have hz:=B.hz2_eq _ y8
       have:=l _ q8;have:=o _ q8
       by_cases fi:i < s-q
       . rw[_IP fi] at hp ⊢;have y9:¬ g i < q:=(by dsimp only[g];rw[_IP fi];omega);have y6:p=0∨p=1∨p=4:=(by omega);rcases y6 with rfl | rfl | rfl
         . right;left;refine ⟨Or.inl ⟨fi,rfl⟩,?_⟩;simp only[Nat.reduceAdd,Nat.reduceMod,Nat.reduceEqDiff,↓reduceIte,x,_IP fi];dsimp only[N0,K];omega
         . right;right;right;right;refine ⟨rfl,?_⟩;simp only[Nat.reduceAdd,Nat.reduceMod,Nat.reduceEqDiff,↓reduceIte,x,_IP fi,q4,hx,_IN y9];dsimp only[N0,K];omega
         . right;right;right;left;refine ⟨rfl,?_⟩;simp only[Nat.reduceAdd,Nat.reduceMod,Nat.reduceEqDiff,↓reduceIte,x,_IP fi,q4,hz];dsimp only[N0,K];omega
       . rw[_IN fi] at hp ⊢;have w4:g i=i-(s-q):=(by dsimp only[g];rw[_IN fi]);have q3:g i < q:=(by omega)
         have:=l _ (by omega:i-(s-q) < s);have:=o _ (by omega:i-(s-q) < s)
         have y6:p=0∨p=1∨p=4∨p=5∨p=6:=(by omega);rcases y6 with rfl | rfl | rfl | rfl | rfl
         . left;refine ⟨fi,rfl,?_⟩;dsimp only[x];rw[_IN fi,_IN fi];simp only[Nat.reduceAdd,Nat.reduceMod,Nat.reduceEqDiff,↓reduceIte];dsimp only[b2,t2,N0,K];split_ifs<;>omega
         . right;right;right;right;refine ⟨rfl,?_⟩;dsimp only[x];rw[_IN fi];simp only[Nat.reduceAdd,Nat.reduceMod,Nat.reduceEqDiff,↓reduceIte,q4];rw[hx,_IP q3,_CA t2 w4];dsimp only[t2,N0,K];split_ifs<;>omega
         . right;right;right;left;refine ⟨rfl,?_⟩;dsimp only[x];rw[_IN fi];simp only[Nat.reduceAdd,Nat.reduceMod,Nat.reduceEqDiff,↓reduceIte,q4];rw[hz,_CA Bo w4];dsimp only[N0,K];omega
         . right;left;refine ⟨Or.inr ⟨fi,rfl⟩,?_⟩;dsimp only[x];rw[_IN fi,_IN fi];simp only[Nat.reduceAdd,Nat.reduceMod,Nat.reduceEqDiff,↓reduceIte,w4];dsimp only[N0,K];omega
         . right;right;left;refine ⟨fi,rfl,?_⟩;dsimp only[x];rw[_IN fi,_IN fi];simp only[Nat.reduceAdd,Nat.reduceMod,Nat.reduceEqDiff,↓reduceIte];dsimp only[b2,N0,K];split_ifs<;>omega
     constructor
     . intro i1 h1 p1' u3' a1 b1 i2 h2 p2' u1' a2 b2' e;have o1:=n i1 h1;have o2:=n i2 h2
       have:=l _ o1;have:=o _ o1;have:=l _ o2;have:=o _ o2
       have q9:=w1 _ o1;have z0:=w1 _ o2;have y3:=w0 _ o1;have y0:=w0 _ o2
       rcases u9 i1 h1 p1' u3' a1 b1 with ⟨f1,q1,d1⟩ | ⟨q1,d1⟩ | ⟨f1,q1,d1⟩ | ⟨q1,d1⟩ | ⟨q1,d1⟩ <;>
       rcases u9 i2 h2 p2' u1' a2 b2' with ⟨f2,q2,d2⟩ | ⟨q2,d2⟩ | ⟨f2,q2,d2⟩ | ⟨q2,d2⟩ | ⟨q2,d2⟩
       all_goals (dsimp only[] at e;rw[d1,d2] at e;clear d1 d2 u9 B hG q6 v4 x v5 t b' v2 v1 v6 v8 u8 u6)
       . exact ⟨by dsimp only[K] at e;omega,by omega⟩
       . exact absurd (by dsimp only[K] at e;omega) (v9 _ o2 (i1-(s-q)) (by omega))
       . dsimp only[b2,N0,K] at e;split_ifs at e<;>omega
       . dsimp only[N0,K] at e;omega
       . dsimp only[t2,N0,K] at e y0;split_ifs at e y0<;>omega
       . exact absurd (by dsimp only[K] at e;omega) (v9 _ o1 (i2-(s-q)) (by omega))
       . have:=y i1 h1 i2 h2 (u5 _ o1 _ o2 (by omega))
         exact ⟨this,by rcases q1 with ⟨_,_⟩ | ⟨_,_⟩<;>rcases q2 with ⟨_,_⟩ | ⟨_,_⟩<;>omega⟩
       . dsimp only[b2,N0,K] at e;split_ifs at e<;>omega
       . dsimp only[N0,K] at e;omega
       . dsimp only[t2,N0,K] at e y0;split_ifs at e y0<;>omega
       . dsimp only[b2,N0,K] at e;split_ifs at e<;>omega
       . dsimp only[b2,N0,K] at e;split_ifs at e<;>omega
       . have:=u4 (i1-(s-q)) (by omega) (i2-(s-q)) (by omega) (by dsimp only[b2,K] at e ⊢;split_ifs at e ⊢<;>omega)
         exact ⟨by omega,by omega⟩
       . exact absurd (by dsimp only[b2,K] at e ⊢;split_ifs at e ⊢<;>omega) (w2 (i1-(s-q)) (by omega) _ o2)
       . exact absurd (by dsimp only[b2,t2,K] at e ⊢;split_ifs at e ⊢<;>omega) (w5 (i1-(s-q)) (by omega) _ o2)
       . dsimp only[N0,K] at e;omega
       . dsimp only[N0,K] at e;omega
       . exact absurd (by dsimp only[b2,K] at e ⊢;split_ifs at e ⊢<;>omega) (w2 (i2-(s-q)) (by omega) _ o1)
       . exact ⟨y i1 h1 i2 h2 (w7 _ o1 _ o2 (by omega)),by omega⟩
       . exact absurd (by dsimp only[t2,K] at e ⊢;split_ifs at e ⊢<;>omega) (w3 _ o1 _ o2)
       . dsimp only[t2,N0,K] at e y3;split_ifs at e y3<;>omega
       . dsimp only[t2,N0,K] at e y3;split_ifs at e y3<;>omega
       . exact absurd (by dsimp only[b2,t2,K] at e ⊢;split_ifs at e ⊢<;>omega) (w5 (i2-(s-q)) (by omega) _ o1)
       . exact absurd (by dsimp only[t2,K] at e ⊢;split_ifs at e ⊢<;>omega) (w3 _ o2 _ o1)
       . exact ⟨y i1 h1 i2 h2 (w6 _ o1 _ o2 (by dsimp only[t2,K] at e ⊢;split_ifs at e ⊢<;>omega)),by omega⟩
     . intro i hi p hp p2' p3';have oi:=n i hi
       have:=l _ oi;have:=o _ oi;have hb:=w1 _ oi;have ht:=w0 _ oi
       rcases u9 i hi p hp p2' p3' with ⟨fi,_,hd⟩ | ⟨_,hd⟩ | ⟨fi,_,hd⟩ | ⟨_,hd⟩ | ⟨_,hd⟩
       . dsimp only[];rw[hd];refine ⟨Or.inl (by dsimp only[K] at *;omega),fun u hu r=>?_⟩;have q7:=B.hx2_lt _ (b ⟨u,r⟩).2;rw[B.hx2_eq _ (b ⟨u,r⟩).2] at q7;rw[t u hu r,B.hx2_eq _ (b ⟨u,r⟩).2,B.hz2_eq _ (b ⟨u,r⟩).2];dsimp only[N0,K] at *;omega
       . dsimp only[];rw[hd];refine ⟨Or.inl (by omega),fun u hu r=>?_⟩;have q7:=B.hx2_lt _ (b ⟨u,r⟩).2;rw[B.hx2_eq _ (b ⟨u,r⟩).2] at q7;rw[t u hu r,B.hx2_eq _ (b ⟨u,r⟩).2,B.hz2_eq _ (b ⟨u,r⟩).2];dsimp only[N0] at *;omega
       . dsimp only[];rw[hd];refine ⟨Or.inr (by dsimp only[b2,K] at *;split_ifs<;>omega),fun u hu r=>?_⟩;rw[t u hu r,B.hx2_eq _ (b ⟨u,r⟩).2,B.hz2_eq _ (b ⟨u,r⟩).2];dsimp only[b2,N0,K] at *;split_ifs<;>omega
       . dsimp only[];rw[hd];refine ⟨Or.inr (by omega),fun u hu r=>?_⟩;rw[t u hu r,B.hx2_eq _ (b ⟨u,r⟩).2,B.hz2_eq _ (b ⟨u,r⟩).2];have hzu:=u8 _ oi u hu r;dsimp only[N0] at *;omega
       . dsimp only[];rw[hd];refine ⟨Or.inr (by dsimp only[t2,K] at *;split_ifs at ht ⊢<;>omega),fun u hu r=>?_⟩;rw[t u hu r,B.hx2_eq _ (b ⟨u,r⟩).2,B.hz2_eq _ (b ⟨u,r⟩).2]
         have z5:=u6 _ oi u hu r;dsimp only[t2,N0,K] at *;split_ifs at z5 ⊢<;>omega)
 have v3:v0++List.replicate (p1+(p2-s)) 3++os =
     (v0++List.replicate (p1+(p2-s)) 3++List.replicate (s-q) 5)++List.replicate q 7:=by
   simp[os]
 have w8:((v0++List.replicate (p1+(p2-s)) 3++List.replicate (s-q) 5)++List.replicate q 7).sum =
     N0+2*K:=by simp[N0,K,smul_eq_mul];omega
 let f':=Equiv.trans (Equiv.cast (_CA Vert v3.symm))
   (Equiv.trans f (finCongr (_CA List.sum v3)))
 have u0:_IJ (fun v=>((f' (next v):ℕ):ℤ)-(f' v:ℕ)):=by
   intro v₁ v₂ e;dsimp only[f'] at e;simp only[Equiv.trans_apply,finCongr_apply,Fin.val_cast] at e;rw[_c5 v3.symm,_c5 v3.symm] at e;exact (Equiv.cast _).injective (q5 e)
 have v7:∀ (j:Fin (List.replicate q 7).length) (p:ℕ) (hp:p < 2),
     (f' ⟨⟨(v0++List.replicate (p1+(p2-s)) 3++List.replicate (s-q) 5).length+j.1,by have:=j.2;simp at this ⊢;omega⟩,
          ⟨p,by rw[_G,_GR (Nat.le_add_right _ _)];simp only[_SC,_GE];omega⟩⟩:ℕ)=x (s-q+j.1) p:=by
   intro j p hp;dsimp only[f'];simp only[Equiv.trans_apply,finCongr_apply,Fin.val_cast,q0]
   let w:=(Equiv.cast (_CA Vert v3.symm)) ⟨⟨(v0++List.replicate (p1+(p2-s)) 3++List.replicate (s-q) 5).length+j.1,by have:=j.2;simp at this ⊢;omega⟩,
          ⟨p,by rw[_G,_GR (Nat.le_add_right _ _)];simp only[_SC,_GE];omega⟩⟩
   have ⟨hc,hp'⟩:=_f1 v3.symm ⟨⟨(v0++List.replicate (p1+(p2-s)) 3++List.replicate (s-q) 5).length+j.1,by have:=j.2;simp at this ⊢;omega⟩,
          ⟨p,by rw[_G,_GR (Nat.le_add_right _ _)];simp only[_SC,_GE];omega⟩⟩
   change w.1.1=_ at hc;change w.2.1=p at hp';simp only[_LA,_LR] at hc
   change (if h1:w.1.1 < v0.length then _ else if h2:w.1.1 < v0.length+(p1+(p2-s)) then _
     else if w.2.1=2 then _ else if w.2.1=3 then _ else if w.2.1=4 then _ else x (w.1.1-(v0.length+(p1+(p2-s)))) w.2.1)=_
   rw[_DN (by omega),_DN (by omega),hp',_IN (by omega),_IN (by omega),_IN (by omega),hc];congr 1;omega
 cases hdual:z
 . refine ⟨fun i=>by simp,f',u0,fun j=>?_⟩;have hj:j.1 < q:=(by simpa using j.2);constructor
   . rw[v7 j 0 (by decide)];simp only[x,b2,hdual,K];rw[_IN (by omega)];simp;omega
   . rw[v7 j 1 (by decide),w8];simp only[x,t2,hdual,K];rw[_IN (by omega)];simp;omega
 . refine _i3 (fun L hL=>by
     simp only[List.mem_append,List.mem_replicate] at hL
     rcases hL with (hL | ⟨_,rfl⟩) | ⟨_,rfl⟩;exact q6 L hL;decide;decide)
     ⟨fun i=>by simp,f',u0,fun j=>?_⟩
   have hj:j.1 < q:=(by simpa using j.2);constructor
   . rw[v7 j 0 (by decide)];simp only[x,b2,hdual,K];rw[_IN (by omega)];simp;omega
   . rw[v7 j 1 (by decide),w8];simp only[x,t2,hdual,K];rw[_IN (by omega)];simp;omega
lemma RegCBase.f56 {e:List ℕ} {q o L_H y:ℕ}
  (B:RegCBase e q o L_H y) (hG:_CG e) (hx0_hi:y+1<=q+o) :
  _CG (e++List.replicate (q+(o-1)) 3++[7]):=by
 let N0:=3*q+3*o+e.sum;have g:=B.hp1_ge;have l:=B.hp2_ge;have hx0:=B.hx0_ge;let d:ℕ->ℕ->ℕ:=fun _ p=>match p with | 0=>0 | 1=>N0+3 | 5=>1 | _=>N0+2
 have ⟨f,_,s⟩:=B.f53 hG 2 1 (by omega) (Equiv.refl _) [7] rfl
  (fun i hi=>by cases i;simp;simp at hi) (by simp) d
  (fun _ hi p v a b c=>by simp at v;match p with | 0 | 1 | 5 | 6=>simp only[d,N0];try omega | 2 | 3 | 4=>omega | n+7=>omega)
  (fun i1 h1 q' g' a1 b1 c1 w h2 o' l' a2 b2 c2 r=>by
   simp at g' l';have:i1=0∧w=0:=⟨by omega,by omega⟩;rcases this with ⟨rfl,rfl⟩
   match q',o' with
   | 0,0 | 1,1 | 5,5 | 6,6=>exact ⟨rfl,rfl⟩
   | 0,1 | 0,5 | 0,6 | 1,0 | 1,5 | 1,6 | 5,0 | 5,1 | 5,6 | 6,0 | 6,1 | 6,5=>simp only[d,N0] at r;omega
   | 2,_ | 3,_ | 4,_ | _,2 | _,3 | _,4=>omega | n+7,_ | _,n+7=>omega)
  (by
   have hx:=B.hx2_eq 0 (by omega);have hz:=B.hz2_eq 0 (by omega)
   have z:∀ p < 7,p≠2->p≠3 ->
      ((if (p+1)%7=2 then 2+B.x2 0 else if (p+1)%7=3 then 2+B.y2 0 else if (p+1)%7=4 then 2+B.z2 0 else d 0 ((p+1)%7):ℕ):ℤ) -
      ((if p=2 then 2+B.x2 0 else if p=3 then 2+B.y2 0 else if p=4 then 2+B.z2 0 else d 0 p:ℕ):ℤ) =
      if p=0 then (N0:ℤ)+3 else if p=1 then (y:ℤ)-(N0:ℤ)-1 else if p=4 then -(N0:ℤ) else if p=5 then (N0:ℤ)+1 else -(N0:ℤ)-2:=by
     intro p v a b
     match p with | 0 | 1 | 4 | 5 | 6=>simp only[Nat.reduceAdd,Nat.reduceMod,Nat.reduceEqDiff,↓reduceIte,d,hx,hz];dsimp only[N0];omega | 2 | 3=>omega | n+7=>omega
   constructor
   . intro i1 h1 q' g' a1 b1 w h2 o' l' a2 b2 r
     have:i1=0∧w=0:=⟨by omega,by omega⟩;rcases this with ⟨rfl,rfl⟩
     simp only[_GZ,Equiv.refl_apply] at r g' l';rw[z q' g' a1 b1,z o' l' a2 b2] at r
     match q',o' with
     | 0,0 | 1,1 | 4,4 | 5,5 | 6,6=>exact ⟨rfl,rfl⟩
     | 0,1 | 0,4 | 0,5 | 0,6 | 1,0 | 1,4 | 1,5 | 1,6 | 4,0 | 4,1 | 4,5 | 4,6
     | 5,0 | 5,1 | 5,4 | 5,6 | 6,0 | 6,1 | 6,4 | 6,5=>simp only[Nat.reduceEqDiff,↓reduceIte,N0] at r;omega
     | 2,_ | 3,_ | _,2 | _,3=>omega | n+7,_ | _,n+7=>omega
   . intro i hi p v a b;have x:i=0:=by omega
     subst x;simp only[_GZ,Equiv.refl_apply] at v ⊢;rw[z p v a b]
     refine ⟨by match p with | 0 | 1 | 4 | 5 | 6=>simp only[Nat.reduceEqDiff,↓reduceIte,N0];omega | 2 | 3=>omega | n+7=>omega,fun u hu t=>?_⟩
     rw[B.hx2_eq u t,B.hz2_eq u t]
     match p with | 0 | 1 | 4 | 5 | 6=>simp only[Nat.reduceEqDiff,↓reduceIte,N0];omega | 2 | 3=>omega | n+7=>omega)
 exact ⟨f,s⟩
lemma RegCBase.f57 {e:List ℕ} {r q L_H x0:ℕ}
   (B:RegCBase e r q L_H x0) (hG:_CG e) (hx0_hi:x0+1<=r+q) :
   _SU (e++List.replicate (r+(q-1)) 3) [9]:=by
 let N0:=3*r+3*q+e.sum;have l:=B.hp1_ge;have o:=B.hp2_ge;have hx0:=B.hx0_ge;let d:ℕ->ℕ->ℕ:=fun _ p=>match p with | 0=>0 | 1=>N0+4 | 5=>2 | 6=>N0+5 | 7=>1 | _=>N0+3
 have ⟨f,g,t⟩:=B.f53 hG 3 1 (by omega) (Equiv.refl _) [9] rfl
   (fun i hi=>by cases i;simp;simp at hi) (by simp) d
   (fun _ hi p y a b c=>by simp at y;match p with | 0 | 1 | 5 | 6 | 7 | 8=>simp only[d,N0];try omega | 2 | 3 | 4=>omega | n+9=>omega)
   (fun i1 h1 r' l' a1 b1 c1 i2 h2 q' o' a2 b2 c2 s=>by
    simp at l' o';have:i1=0∧i2=0:=⟨by omega,by omega⟩;rcases this with ⟨rfl,rfl⟩
    match r',q' with
    | 0,0 | 1,1 | 5,5 | 6,6 | 7,7 | 8,8=>exact ⟨rfl,rfl⟩
    | 0,1 | 0,5 | 0,6 | 0,7 | 0,8 | 1,0 | 1,5 | 1,6 | 1,7 | 1,8
    | 5,0 | 5,1 | 5,6 | 5,7 | 5,8 | 6,0 | 6,1 | 6,5 | 6,7 | 6,8
    | 7,0 | 7,1 | 7,5 | 7,6 | 7,8 | 8,0 | 8,1 | 8,5 | 8,6 | 8,7=>simp only[d,N0] at s;omega
    | 2,_ | 3,_ | 4,_ | _,2 | _,3 | _,4=>omega | n+9,_ | _,n+9=>omega)
   (by
    have hx:=B.hx2_eq 0 (by omega);have hz:=B.hz2_eq 0 (by omega)
    have hd:∀ p < 9,p≠2->p≠3 ->
       ((if (p+1)%9=2 then 3+B.x2 0 else if (p+1)%9=3 then 3+B.y2 0 else if (p+1)%9=4 then 3+B.z2 0 else d 0 ((p+1)%9):ℕ):ℤ) -
       ((if p=2 then 3+B.x2 0 else if p=3 then 3+B.y2 0 else if p=4 then 3+B.z2 0 else d 0 p:ℕ):ℤ) =
       if p=0 then (N0:ℤ)+4 else if p=1 then (x0:ℤ)-(N0:ℤ)-1 else if p=4 then -(N0:ℤ) else if p=5 then (N0:ℤ)+3 else if p=6 then -(N0:ℤ)-4 else if p=7 then (N0:ℤ)+2 else -(N0:ℤ)-3:=by
      intro p y a b
      match p with | 0 | 1 | 4 | 5 | 6 | 7 | 8=>simp only[Nat.reduceAdd,Nat.reduceMod,Nat.reduceEqDiff,↓reduceIte,d,hx,hz];dsimp only[N0];omega | 2 | 3=>omega | n+9=>omega
    constructor
    . intro i1 h1 r' l' a1 b1 i2 h2 q' o' a2 b2 s
      have:i1=0∧i2=0:=⟨by omega,by omega⟩;rcases this with ⟨rfl,rfl⟩
      simp only[_GZ,Equiv.refl_apply] at s l' o';rw[hd r' l' a1 b1,hd q' o' a2 b2] at s
      match r',q' with
      | 0,0 | 1,1 | 4,4 | 5,5 | 6,6 | 7,7 | 8,8=>exact ⟨rfl,rfl⟩
      | 0,1 | 0,4 | 0,5 | 0,6 | 0,7 | 0,8 | 1,0 | 1,4 | 1,5 | 1,6 | 1,7 | 1,8
      | 4,0 | 4,1 | 4,5 | 4,6 | 4,7 | 4,8 | 5,0 | 5,1 | 5,4 | 5,6 | 5,7 | 5,8
      | 6,0 | 6,1 | 6,4 | 6,5 | 6,7 | 6,8 | 7,0 | 7,1 | 7,4 | 7,5 | 7,6 | 7,8
      | 8,0 | 8,1 | 8,4 | 8,5 | 8,6 | 8,7=>simp only[Nat.reduceEqDiff,↓reduceIte,N0] at s;omega
      | 2,_ | 3,_ | _,2 | _,3=>omega | n+9,_ | _,n+9=>omega
    . intro i hi p y a b;have v0:i=0:=by omega
      subst v0;simp only[_GZ,Equiv.refl_apply] at y ⊢;rw[hd p y a b]
      refine ⟨by match p with | 0 | 1 | 4 | 5 | 6 | 7 | 8=>simp only[Nat.reduceEqDiff,↓reduceIte,N0];omega | 2 | 3=>omega | n+9=>omega,fun u hu x=>?_⟩
      rw[B.hx2_eq u x,B.hz2_eq u x]
      match p with | 0 | 1 | 4 | 5 | 6 | 7 | 8=>simp only[Nat.reduceEqDiff,↓reduceIte,N0];omega | 2 | 3=>omega | n+9=>omega)
 have z:(e++List.replicate (r+(q-1)) 3++[9]).sum=N0+6:=by
   simp[N0,smul_eq_mul];omega
 refine ⟨fun i=>by rcases i with ⟨v,w⟩;simp at w;subst w;simp only[_G,_GZ];omega,f,t,fun i=>?_⟩;rcases i with ⟨v,w⟩;simp at w;subst w;constructor
 . rw[g];simp[d]
 . rw[g,z];simp[d]
lemma RegCBase.f58 {d:List ℕ} {t u L_H v:ℕ}
   (B:RegCBase d t u L_H v) (w:_CG d)
   (s q:ℕ) (hs_pos:1<=s) (e:q<=s) (hs1:s<=t-2) (hs2:v+s<=t+u)
   (hcond:q=0∨q+2<=s∨(q+1=s∧s%2=1)) :
   _SU (d++List.replicate (t+(u-s)) 3++List.replicate (s-q) 5) (List.replicate q 5):=by
 have hp1:=B.hp1_ge;have hp2:=B.hp2_ge;have hx0:=B.hx0_ge;have hx0e:=B.hx0_even;let Bo:ℕ->ℕ:=fun r=>s-r
 let To:ℕ->ℕ:=fun r =>
   if s=1 then 1
   else if s=2 then 2-r
   else if s%2=1 then (if r+1 < s then s-1 - r else s)
   else (if r+2 < s then s-1 - r else if r+2=s then s else 1)
 refine B.f54 w s q e (by omega) Bo To ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 all_goals clear B w d L_H
 . intro r o;dsimp only[Bo];omega
 . intro r o;dsimp only[To];split_ifs<;>omega
 . intro n l f g b;dsimp only[Bo] at b;omega
 . intro n l f g b;dsimp only[To] at b;split_ifs at b<;>omega
 . intro r o;dsimp only[Bo,To];split_ifs<;>omega
 . intro n l f g b;dsimp only[Bo,To] at b;split_ifs at b<;>omega
 . intro n l f g b;dsimp only[Bo] at b;omega
 . intro n l f g b;dsimp only[To] at b;split_ifs at b<;>omega
 . intro n l f g b;dsimp only[Bo,To] at b;split_ifs at b<;>omega
 . intro r o;dsimp only[To];split_ifs<;>omega
 . intro r o;dsimp only[To];split_ifs<;>omega
lemma RegCBase.f59 {g:List ℕ} {p1 r L_H x0:ℕ}
   (B:RegCBase g p1 r L_H x0) (hG:_CG g) (v0:∀ L ∈ g,2<=L)
   (hs2:x0+2<=p1+r) :
   _SU (g++List.replicate (p1+(r-2)) 3++List.replicate 1 5) (List.replicate 1 7):=by
 have e:=B.hp1_ge;have hp2:=B.hp2_ge;have hx0:=B.hx0_ge;have hx0e:=B.hx0_even;let b:Fin r ≃ Fin r:=Equiv.swap ⟨1,by omega⟩ ⟨2,by omega⟩;have f:(b ⟨0,by omega⟩).1=0:=(by simp[b,Equiv.swap_apply_of_ne_of_ne]);have e':(b ⟨1,by omega⟩).1=2:=(by simp[b])
 have w:∀ u (v:2<=u) (d:u < r),1<=(b ⟨u,d⟩).1:=by
   intro u v d;by_cases s:u=2
   . subst s;simp[b]
   . have x:(⟨u,d⟩:Fin r)≠⟨1,by omega⟩:=fun h=>by have:=_CA Fin.val h;dsimp only at this;omega
     have y:(⟨u,d⟩:Fin r)≠⟨2,by omega⟩:=fun h=>by have:=_CA Fin.val h;dsimp only at this;omega
     have:b ⟨u,d⟩=⟨u,d⟩:=Equiv.swap_apply_of_ne_of_ne x y
     rw[this];dsimp only;omega
 let Bo:ℕ->ℕ:=fun i=>if i=0 then 2 else 1;let To:ℕ->ℕ:=fun i=>if i=0 then 1 else 3;refine B.f55 hG v0 2 1 (by omega) (by omega) (by omega) false b Bo To ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 . intro i hi;match i with | 0 | 1=>decide | n+2=>omega
 . intro i hi;match i with | 0 | 1=>decide | n+2=>omega
 . intro o t l s q;match o,l with | 0,0 | 1,1=>rfl | 0,1 | 1,0=>simp[Bo] at q | n+2,_ | _,n+2=>omega
 . intro o t l s q;match o,l with | 0,0 | 1,1=>rfl | 0,1 | 1,0=>simp[To] at q | n+2,_ | _,n+2=>omega
 . intro i hi j z;match i,j with | 0,0 | 1,0=>decide | n+2,_ | _,n+1=>omega
 . intro i hi j z;match i,j with | 0,0 | 1,0=>decide | n+2,_ | _,n+1=>omega
 . intro o t l s q;match o,l with | 0,0 | 1,1=>rfl | 0,1 | 1,0=>simp[Bo,To] at q | n+2,_ | _,n+2=>omega
 . intro i hi j z;match i,j with | 0,0 | 1,0=>decide | n+2,_ | _,n+1=>omega
 . intro j1 t j2 s _;omega
 . intro o t l s q;match o,l with
   | 0,0 | 1,1=>rfl
   | 0,1 | 1,0=>simp[f,e',Bo] at q
   | n+2,_ | _,n+2=>omega
 . intro o t l s q;match o,l with
   | 0,0 | 1,1=>rfl
   | 0,1 | 1,0=>simp[f,e',To] at q
   | n+2,_ | _,n+2=>omega
 . intro j z i hi;match j,i with
   | 0,0 | 0,1=>simp[f,e',Bo,To]
   | n+1,_ | _,n+2=>omega
 . intro j z i hi;match j,i with
   | 0,0 | 0,1=>simp[f,e',To];try omega
   | n+1,_ | _,n+2=>omega
 . intro o t l s;match o,l with
   | 0,0 | 0,1 | 1,0 | 1,1=>simp[f,e',Bo,To];omega
   | n+2,_ | _,n+2=>omega
 . intro i hi;match i with | 0 | 1=>simp[f,e',Bo];omega | n+2=>omega
 . intro i hi;match i with | 0 | 1=>simp[f,e',To];omega | n+2=>omega
 . intro i hi u v d;have:=w u v d;match i with | 0 | 1=>simp[f,e',Bo];omega | n+2=>omega
 . intro i hi u v d;have:=w u v d;match i with | 0 | 1=>simp[f,e',To];omega | n+2=>omega
lemma RegCBase.f60 {b:List ℕ} {o r L_H v:ℕ}
   (B:RegCBase b o r L_H v) (w:_CG b) (l:∀ L ∈ b,2<=L)
   (s:ℕ) (hs2:2<=s) (hsev:s%2=0) (_hs_p1:s<=o-2) (hs_p2:v+s<=o+r) :
   _SU (b++List.replicate (o+(r-s)) 3++List.replicate 0 5) (List.replicate s 7):=by
 have hp1:=B.hp1_ge;have hp2:=B.hp2_ge;have hx0:=B.hx0_ge;have hx0e:=B.hx0_even;let Bo:ℕ->ℕ:=fun i=>s-i;let To:ℕ->ℕ:=fun i=>if i=0 then 2*s else s-i;rw[<- Nat.sub_self s]
 refine B.f55 w l s s (by omega) (le_refl s) (by omega) false (Equiv.refl _) Bo To
   ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 all_goals clear B w l b L_H
 . intro i hi;dsimp only[Bo];omega
 . intro i hi;dsimp only[To];split_ifs<;>omega
 . intro n f g e d;dsimp only[Bo] at d;omega
 . intro n f g e d;dsimp only[To] at d;split_ifs at d<;>omega
 . intro i hi j q;dsimp only[Bo];simp;omega
 . intro i hi j q;dsimp only[To];simp;split_ifs<;>omega
 . intro n f g e d;dsimp only[Bo,To] at d;split_ifs at d<;>omega
 . intro i hi j q;dsimp only[Bo,To];simp;split_ifs<;>omega
 . intro j1 f j2 e d;dsimp only[To] at d;simp at d;split_ifs at d<;>omega
 . intro n f g e d;dsimp only[Bo] at d;simp at d;omega
 . intro n f g e d;simp[f,e] at d;omega
 . intro j q i hi;dsimp only[Bo,To];simp;split_ifs<;>omega
 . intro j q i hi;dsimp only[To];simp[hi];split_ifs<;>omega
 . intro n f g e;dsimp only[Bo];simp[e];omega
 . intro i hi;dsimp only[Bo];simp;omega
 . intro i hi;simp[hi];omega
 . intro i hi u x t;dsimp only[Bo];simp;omega
 . intro i hi u x t;simp[hi];omega
lemma RegCBase.f61 {b:List ℕ} {o r L_H v:ℕ}
   (B:RegCBase b o r L_H v) (w:_CG b) (l:∀ L ∈ b,2<=L)
   (s:ℕ) (hs3:3<=s) (hsod:s%2=1) (hs_p1:s<=o-2) (hs_p2:v+s<=o+r) :
   _SU (b++List.replicate (o+(r-s)) 3++List.replicate 0 5) (List.replicate s 7):=by
 have hp1:=B.hp1_ge;have hp2:=B.hp2_ge;have hx0:=B.hx0_ge;have hx0e:=B.hx0_even;let Bo:ℕ->ℕ:=fun i=>if i=0 then s-1 else if i=1 then 2*s else s-i;let To:ℕ->ℕ:=fun i=>s-i;rw[<- Nat.sub_self s]
 refine B.f55 w l s s (by omega) (le_refl s) (by omega) true (Equiv.refl _) Bo To
   ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 all_goals clear B w l b L_H
 . intro i hi;dsimp only[Bo];split_ifs<;>omega
 . intro i hi;dsimp only[To];omega
 . intro n f g e d;dsimp only[Bo] at d;split_ifs at d<;>omega
 . intro n f g e d;dsimp only[To] at d;omega
 . intro i hi j q;dsimp only[Bo];simp;split_ifs<;>omega
 . intro i hi j q;dsimp only[To];simp;omega
 . intro n f g e d;dsimp only[Bo,To] at d;split_ifs at d<;>omega
 . intro i hi j q;dsimp only[Bo,To];simp;split_ifs<;>omega
 . intro j1 f j2 e d;dsimp only[To] at d;simp at d;omega
 . intro n f g e d;dsimp only[Bo] at d;simp at d;split_ifs at d<;>omega
 . intro n f g e d;simp[f,e] at d;omega
 . intro j q i hi;dsimp only[Bo,To];simp;split_ifs<;>omega
 . intro j q i hi;dsimp only[To];simp[hi];omega
 . intro n f g e;dsimp only[Bo];simp[e];split_ifs<;>omega
 . intro i hi;dsimp only[Bo];simp;split_ifs<;>omega
 . intro i hi;simp[hi];omega
 . intro i hi u x t;dsimp only[Bo];simp;split_ifs<;>omega
 . intro i hi u x t;simp[hi];omega
def _f8:ℕ->ℕ | 0=>1 | 1=>3 | 2=>0 | 3=>2 | n=>n
def _s2:ℕ->ℕ | 0=>2 | 1=>0 | 2=>3 | 3=>1 | n=>n
def _q5:ℕ->ℕ | 0=>2 | 1=>7 | 2=>3 | _=>1
def _l7:ℕ->ℕ | 0=>2 | 1=>1 | 2=>3 | _=>4
lemma _u4:∀ i < 4,1<=_q5 i∧_q5 i<=4+3:=by decide
lemma _t8:∀ i < 4,1<=_l7 i∧_l7 i<=4+3:=by decide
lemma _u0:∀ i1 < 4,∀ i2 < 4,_q5 i1=_q5 i2->i1=i2:=by decide
lemma _u2:∀ i1 < 4,∀ i2 < 4,_l7 i1=_l7 i2->i1=i2:=by decide
lemma _u7:∀ i < 4,∀ j < 3,_q5 i≠(if true then 4+3-1 - j else 4+3-j):=by decide
lemma _t4:∀ i < 4,∀ j < 3,_l7 i≠(if true then 4+3-j else 4+3-1 - j):=by decide
lemma _u1:∀ i1 < 4,∀ i2 < 4,_q5 i1+_l7 i1=_q5 i2+_l7 i2->i1=i2:=by decide
lemma _t9:∀ i < 4,∀ j < 3,_q5 i+_l7 i≠2*(4+3)-1 - 2*j:=by decide
lemma _t5:∀ j1 < 3,∀ j2 < 3,_l7 j1+(if true then 4+3-1 - j1 else 4+3-j1)=_l7 j2+(if true then 4+3-1 - j2 else 4+3-j2)->j1=j2:=by decide
lemma _u5:∀ i1 < 4,∀ i2 < 4,(_f8 i1:ℤ)-(_q5 i1:ℤ)=(_f8 i2:ℤ)-(_q5 i2:ℤ)->i1=i2:=by decide
lemma _t7:∀ i1 < 4,∀ i2 < 4,(_f8 i1:ℤ)-((if i1 < 3 then (if true then 4+3-i1 else 4+3-1 - i1) else _l7 i1:ℕ):ℤ)=(_f8 i2:ℤ)-((if i2 < 3 then (if true then 4+3-i2 else 4+3-1 - i2) else _l7 i2:ℕ):ℤ)->i1=i2:=by decide
lemma _u6:∀ j < 3,∀ i < 4,-((_l7 j+(if true then 4+3-1 - j else 4+3-j):ℕ):ℤ)≠(_f8 i:ℤ)-(_q5 i:ℤ):=by decide
lemma _t6:∀ j < 3,∀ i < 4,-((_l7 j+(if true then 4+3-1 - j else 4+3-j):ℕ):ℤ) < 8+(_f8 i:ℤ)-((if i < 3 then (if true then 4+3-i else 4+3-1 - i) else _l7 i:ℕ):ℤ):=by decide
lemma _u3:∀ i1 < 4,∀ i2 < 4,(_f8 i1:ℤ)-(_q5 i1:ℤ) < 8+(_f8 i2:ℤ)-((if i2 < 3 then (if true then 4+3-i2 else 4+3-1 - i2) else _l7 i2:ℕ):ℤ):=by decide
lemma _t2:∀ i < 4,(_f8 i:ℤ)-(_q5 i:ℤ)<=1:=by decide
lemma _t3:∀ i < 4,(_f8 i:ℤ)-((if i < 3 then (if true then 4+3-i else 4+3-1 - i) else _l7 i:ℕ):ℤ)<=0:=by decide
lemma RegCBase.f62 {e:List ℕ} {w g L_H z:ℕ}
  (B:RegCBase e w g L_H z) (hG:_CG e) (v0:∀ L ∈ e,2<=L)
  (hx0_8:8<=z) (_hs_p1:4<=w-2) (hs_p2:z+4<=w+g) :
  _SU (e++List.replicate (w+(g-4)) 3++List.replicate 1 5) (List.replicate 3 7):=by
 have hp1:=B.hp1_ge;have hp2:=B.hp2_ge;have hx0:=B.hx0_ge
 let d:Fin g ≃ Fin g :=
  { toFun:=fun x=>⟨_f8 x.1,by cases hx:x.1 with | zero=>simp[_f8];omega | succ n=>cases n with | zero=>simp[_f8];omega | succ n=>cases n with | zero=>simp[_f8];omega | succ n=>cases n with | zero=>simp[_f8];omega | succ n=>have:=x.2;simp[_f8];omega⟩
    invFun:=fun x=>⟨_s2 x.1,by cases hx:x.1 with | zero=>simp[_s2];omega | succ n=>cases n with | zero=>simp[_s2];omega | succ n=>cases n with | zero=>simp[_s2];omega | succ n=>cases n with | zero=>simp[_s2];omega | succ n=>have:=x.2;simp[_s2];omega⟩
    left_inv:=fun ⟨v,hv⟩=>by ext;cases v with | zero=>rfl | succ n=>cases n with | zero=>rfl | succ n=>cases n with | zero=>rfl | succ n=>cases n with | zero=>rfl | succ n=>rfl
    right_inv:=fun ⟨v,hv⟩=>by ext;cases v with | zero=>rfl | succ n=>cases n with | zero=>rfl | succ n=>cases n with | zero=>rfl | succ n=>cases n with | zero=>rfl | succ n=>rfl }
 have b:∀ i (hi:i < g),(d ⟨i,hi⟩).1=_f8 i:=fun _ _=>rfl
 have t:∀ u (q:4<=u) (f:u < g),(d ⟨u,f⟩).1=u:=fun u q f=>by
  rw[b];cases u with | zero=>omega | succ n=>cases n with | zero=>omega | succ n=>cases n with | zero=>omega | succ n=>cases n with | zero=>omega | succ n=>rfl
 refine B.f55 hG v0 4 3 (by decide) (by decide) (by omega) true d _q5 _l7
  _u4 _t8 _u0 _u2 _u7 _t4 _u1 _t9 _t5
  (fun s r l o y=>_u5 s r l o (by simpa only[b] using y))
  (fun s r l o y=>_t7 s r l o (by simpa only[b] using y))
  (fun j hj i hi=>by simpa only[b] using _u6 j hj i hi)
  (fun j hj i hi=>by have:=_t6 j hj i hi;rw[b];omega)
  (fun s r l o=>by have:=_u3 s r l o;rw[b,b];omega)
  (fun i hi=>by have:=_t2 i hi;rw[b];omega)
  (fun i hi=>by have:=_t3 i hi;rw[b];omega)
  (fun i hi u q f=>by have:=_t2 i hi;rw[b,t u q f];omega)
  (fun i hi u q f=>by have:=_t3 i hi;rw[b,t u q f];omega)
set_option maxHeartbeats 800000 in
lemma RegCBase.f63 {e:List ℕ} {v x L_H z:ℕ}
   (B:RegCBase e v x L_H z) (hG:_CG e) (r:∀ L ∈ e,2<=L)
   (s:ℕ) (hs6:6<=s) (hsev:s%2=0) (hs_p1:s<=v-2) (hs_p2:z+s<=v+x) :
   _SU (e++List.replicate (v+(x-s)) 3++List.replicate 1 5) (List.replicate (s-1) 7):=by
 have hp1:=B.hp1_ge;have hp2:=B.hp2_ge;have hx0:=B.hx0_ge;have hx0e:=B.hx0_even;let q:=s-1;let d:=if s%4=2 then s/2-1 else s/2
 have hsrc_rng:2<=d∧d<=s-2∧(s%4=2->2*d+2=s)∧(s%4≠2->2*d=s)∧(2*d+1≠s):=by
   dsimp only[d];split_ifs<;>omega
 clear_value d;let Bo:ℕ->ℕ:=fun i=>if i=0 then 2*s-1 else s-i
 let To:ℕ->ℕ:=fun i =>
   if i=0 then s-1 - d
   else if i<=d then s-i
   else if i < q then s-1 - i
   else s
 have hsq:s+q=2*s-1:=(by omega);have o:s-q=1:=(by omega);have f:=B.f55 hG r s q (by omega) (by omega) (by omega) true (Equiv.refl _) Bo To;rw[o] at f;refine f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 all_goals clear f B hG r e L_H
 . intro i hi;dsimp only[Bo];split_ifs<;>omega
 . intro i hi;dsimp only[To];split_ifs<;>omega
 . intro t l n g b;dsimp only[Bo] at b;split_ifs at b<;>omega
 . intro t l n g b;dsimp only[To] at b;split_ifs at b<;>omega
 . intro i hi j w;dsimp only[Bo];simp;split_ifs<;>omega
 . intro i hi j w;dsimp only[To];simp;split_ifs<;>omega
 . intro t l n g b;dsimp only[Bo,To] at b;split_ifs at b<;>omega
 . intro i hi j w;dsimp only[Bo,To];simp;split_ifs<;>omega
 . intro j1 l j2 g b;dsimp only[To] at b;simp at b;split_ifs at b<;>omega
 . intro t l n g b;dsimp only[Bo] at b;simp at b;split_ifs at b<;>omega
 . intro t l n g b;dsimp only[To] at b;simp at b;split_ifs at b<;>omega
 . intro j w i hi;dsimp only[Bo,To];simp;split_ifs<;>omega
 . intro j w i hi;dsimp only[To];simp;split_ifs<;>omega
 . intro t l n g;dsimp only[Bo,To];simp;split_ifs<;>omega
 . intro i hi;dsimp only[Bo];simp;split_ifs<;>omega
 . intro i hi;dsimp only[To];simp;split_ifs<;>omega
 . intro i hi u hu y;dsimp only[Bo];simp;split_ifs<;>omega
 . intro i hi u hu y;dsimp only[To];simp;split_ifs<;>omega
lemma _m {d qs:List ℕ} (L0:ℕ)
  (v:∀ k ∈ qs,L0<=k∧(k-L0)%2=0)
  (x:_SU d (List.replicate qs.length L0)) :
  _CG (d++qs):=by
 let g:=_e0 qs;have f:g.Perm qs:=_h4 qs;have r:g.length=qs.length:=f.length_eq;have n:∀ k ∈ g,L0<=k∧(k-L0)%2=0:=fun k u=>v k (f.subset u);let o:=g.map (fun k=>(k-L0)/2)
 have s:o.Pairwise (·>=·):=by
  rw[List.pairwise_map];exact (_e8 qs).imp (fun {a b} hab=>by omega)
 have q:List.zipWith (fun a e=>a+2*e) (List.replicate g.length L0) o=g:=by
  suffices ∀ l:List ℕ,(∀ k ∈ l,L0<=k∧(k-L0)%2=0) ->
    List.zipWith (fun a e=>a+2*e) (List.replicate l.length L0) (l.map fun k=>(k-L0)/2)=l from
   this g n
  intro l
  induction l with
  | nil=>intro _;simp
  | cons a tl ih =>
   intro y;have ha:=y a List.mem_cons_self;have t:∀ k ∈ tl,L0<=k∧(k-L0)%2=0:=fun k u=>y k (List.mem_cons_of_mem a u);simp only[List.length_cons,List.replicate_succ,List.map_cons,List.zipWith_cons_cons];exact congrArg₂ List.cons (by omega) (ih t)
 have x':_SU d (List.replicate g.length L0):=(by rwa[r]);have w:=_e1 o.sum d (List.replicate g.length L0) o (le_refl _) (by simp[o]) s x';rw[q] at w;exact _a9 (List.Perm.append_left d f) w
lemma RegCBase.f64 {g:List ℕ} {z p2 L_H x0:ℕ}
   (B:RegCBase g z p2 L_H x0) (hG:_CG g) (v:∀ L ∈ g,2<=L)
   (v6:8<=x0) (e:List ℕ) (v5:∀ L ∈ e,5<=L∧L%2=1)
   (v3:e.length<=z-2) (v2:x0+e.length<=z+p2) :
   _CG (g++List.replicate (z+p2-e.length) 3++e):=by
 have hp1:=B.hp1_ge;have hp2:=B.hp2_ge;have hx0:=B.hx0_ge;let s:=e.length;have w0:z+p2-s=z+(p2-s):=(by omega);rw[w0]
 by_cases w9:s=0
 . have w6:e=[]:=List.eq_nil_of_length_eq_zero w9;subst w6;simpa[s] using B.toGDL hG
 .
   let qs:=e.filter (fun L=>decide (7<=L));let u:=e.filter (fun L=>!decide (7<=L))
   have f:e.Perm (u++qs):=by
     suffices ∀ l:List ℕ,l.Perm (l.filter (fun L=>!decide (7<=L))++l.filter (fun L=>decide (7<=L))) from
       this e
     intro l;induction l with
     | nil=>simp
     | cons a tl ih =>
       by_cases h7:7<=a
       . simp only[List.filter_cons,decide_eq_true h7,_N,_F,↓reduceIte];exact (List.Perm.cons a ih).trans (List.perm_middle.symm)
       . simp only[List.filter_cons,decide_eq_false h7,Bool.not_false,↓reduceIte,List.cons_append];exact List.Perm.cons a ih
   have w:u=List.replicate u.length 5:=by
     apply List.eq_replicate_iff.mpr;refine ⟨rfl,fun x hx=>?_⟩;rcases List.mem_filter.mp hx with ⟨r,v9⟩
     have:=v5 x r;simp at v9;omega
   have d:∀ L ∈ qs,7<=L∧L%2=1:=fun L hL=>by
     rcases List.mem_filter.mp hL with ⟨r,h7⟩
     have:=v5 L r;simp at h7;omega
   let q:=qs.length
   have hlen_sum:u.length+q=s:=by
     have:=f.length_eq;simp at this;omega
   have y:u.length=s-q:=(by omega)
   have b:_CG (g++List.replicate (z+(p2-s)) 3++List.replicate (s-q) 5++qs) ->
       _CG (g++List.replicate (z+(p2-s)) 3++e):=by
     intro w1
     have hp:(g++List.replicate (z+(p2-s)) 3++List.replicate (s-q) 5++qs).Perm
         (g++List.replicate (z+(p2-s)) 3++e):=by
       rw[_AA,<- y,<- w];exact List.Perm.append_left _ f.symm
     exact _a9 hp w1
   by_cases v1:q=0∨q+2<=s∨(q+1=s∧s%2=1)
   . apply b
     exact _m 5 (fun L hL=>by have:=d L hL;omega)
       (B.f58 hG s q (by omega) (by omega) v3 v2 v1)
   .
     by_cases w3:s=1
     . have v8:q=1:=(by omega)
       have o:∃ L,qs=[L]:=by
         cases hq:qs with | nil=>simp[q,hq] at v8 | cons L tl =>
           cases tl with | nil=>exact ⟨L,rfl⟩ | cons _ _=>simp[q,hq] at v8
       rcases o with ⟨L,n⟩;have hL7:=d L (by rw[n];simp);apply b;rw[show s-q=0 by omega,List.replicate_zero,List.append_nil,w3]
       by_cases h7:L=7
       . rw[n,h7];exact B.f56 hG (by omega)
       . have w7:=B.f57 hG (by omega);have hG9:=_m 9 (qs:=[L]) (fun x hx=>by simp at hx;subst hx;omega) (by simpa using w7);rwa[n]
     . by_cases v7:s=2∧q=1
       . rcases v7 with ⟨w5,v4⟩;apply b;rw[w5,v4];have hU:=B.f59 hG v (by omega);exact _m 7 (fun L hL=>by have:=d L hL;omega) (by simpa[q,v4] using hU)
       . by_cases w4:q=s
         . apply b;rw[show s-q=0 by omega]
           by_cases t:s%2=0
           . have hU:=B.f60 hG v s (by omega) t v3 v2;exact _m 7 (fun L hL=>by have:=d L hL;omega) (by simpa[q,w4] using hU)
           . have hU:=B.f61 hG v s (by omega) (by omega) v3 v2;exact _m 7 (fun L hL=>by have:=d L hL;omega) (by simpa[q,w4] using hU)
         .
           have v0:q=s-1:=(by omega);have t:s%2=0:=(by omega);have hs4:4<=s:=(by omega);apply b;rw[show s-q=1 by omega]
           by_cases w2:s=4
           . rw[w2];have w8:qs.length=3:=(by omega);have hU:=B.f62 hG v v6 (by omega) (by omega);exact _m 7 (fun L hL=>by have:=d L hL;omega) (by rwa[w8])
           . have hU:=B.f63 hG v s (by omega) t v3 v2;exact _m 7 (fun L hL=>by have:=d L hL;omega) (by simpa[q,v0] using hU)
def _C0 (c d:ℕ) (b:List ℕ):Prop :=
 if c=1 then _CG (List.replicate d 3++b)
 else _CG (4::(List.replicate d 3++b))
def _g6 (c:ℕ) (h:ℤ):Bool :=
 if c==1 then decide (h=0)||(decide (6<=h)&&decide (h%3=0))
 else decide (4<=h)&&decide ((h-4)%3=0)
lemma _f9
   (l:_CG [4])
   (d:∀ n,2<=n->_CG (List.replicate n 3))
   (f:∀ n,1<=n->_CG (4::List.replicate n 3))
   {c:ℕ} (o:c=1∨c=2) {h:ℕ} (e:_g6 c (h:ℤ)=true) :
   ∃ ks_H:List ℕ,_CG ks_H∧(∀ L ∈ ks_H,2<=L)∧ks_H.sum=h ∧
     (∀ a,(if c=1 then List.replicate (h/3+a) 3 else 4::List.replicate ((h-4)/3+a) 3) =
        ks_H++List.replicate a 3):=by
 rcases o with rfl | rfl
 . simp only[_g6,_BS,↓reduceIte,_O,_A,_D] at e;refine ⟨List.replicate (h/3) 3,?_,?_,?_,?_⟩
   . rcases e with g | ⟨h6,hm⟩
     . have:h/3=0:=by omega
       rw[this,List.replicate_zero];exact _f7
     . exact d (h/3) (by omega)
   . intro L b;rw[(List.mem_replicate.mp b).2];omega
   . simp only[_SR,smul_eq_mul];omega
   . intro a;simp only[↓reduceIte,List.replicate_add]
 . simp only[_g6,show (2==1)=false by decide,_F,↓reduceIte,_A,_D] at e;refine ⟨4::List.replicate ((h-4)/3) 3,?_,?_,?_,?_⟩
   . by_cases g:(h-4)/3=0
     . rw[g,List.replicate_zero];exact l
     . exact f ((h-4)/3) (by omega)
   . intro L b;rcases List.mem_cons.mp b with rfl | b'
     . omega
     . rw[(List.mem_replicate.mp b').2];omega
   . simp only[List.sum_cons,_SR,smul_eq_mul];omega
   . intro a;simp only[show (2:ℕ)≠1 by decide,↓reduceIte,List.cons_append,List.replicate_add]
lemma _k7
   (h4:_CG [4])
   (w:∀ n,2<=n->_CG (List.replicate n 3))
   (v:∀ n,1<=n->_CG (4::List.replicate n 3))
   (b:_RC) (s:_b b=true)
   {c u:ℕ} (hc:c=1∨c=2) {d:List ℕ} (t:∀ L ∈ d,5<=L∧L%2=1)
   (q:_g6 c (b.h:ℤ)=true)
   (k:ℕ)
   (f:u+d.length=b.f84+b.f85+2*b.step*k+(if c=1 then b.h/3 else (b.h-4)/3))
   (o:8<=(if b.hs<=1 then b.f84+b.step*k+b.h else b.f84+b.step*k))
   (z:d.length<=b.f84+b.step*k-2)
   (y:(if b.hs<=1 then b.f84+b.step*k+b.h else b.f84+b.step*k)+d.length<=(b.f84+b.step*k)+(b.f85+b.step*k)) :
   _C0 c u d:=by
 rcases _f9 h4 w v hc q with ⟨ks_H,hG,x,l,g⟩;rcases _e6 b s l k with ⟨B⟩;have r:=B.f64 hG x o d t z y;have e:=g ((b.f84+b.step*k)+(b.f85+b.step*k)-d.length);unfold _C0;have h2sk:b.step*k+b.step*k=2*b.step*k:=(by ring);rcases hc with rfl | rfl
 . simp only[↓reduceIte] at e f ⊢
   have:b.h/3+(b.f84+b.step*k+(b.f85+b.step*k)-d.length)=u:=by omega
   rw[this] at e;rwa[e]
 . simp only[show (2:ℕ)≠1 by decide,↓reduceIte] at e f ⊢
   have:(b.h-4)/3+(b.f84+b.step*k+(b.f85+b.step*k)-d.length)=u:=by omega
   rw[this] at e;rw[<- List.cons_append,e];exact r
def _n (b:List _RC):Bool :=
 decide (b.length=24) &&
 (List.range 2).all (fun g =>
  let c:=g+1
  (List.range 12).all fun d =>
   match b[g*12+d]? with
   | none=>false
   | some sp =>
    let l:=if c==1 then sp.h/3 else (sp.h-4)/3;let f:=sp.f84+sp.f85+l;let e:=if sp.hs<=1 then sp.h else 0
    _g6 c (sp.h:ℤ) &&
    decide (sp.step=6) &&
    decide (f<=74) &&
    decide (f%12=d) &&
    decide (8<=sp.f84+e) &&
    decide (f+4<=2*sp.f84+36) &&
    decide (f+2*e<=2*sp.f85+36))
def _a (c:ℕ) (b:List (ℕ × List (List ℕ))):Bool :=
 b.all fun p =>
  let d:=if c==1 then List.replicate p.1 3 else 4::List.replicate p.1 3
  (p.2.map List.length==d)&&_a0 d.sum p.2
def _c4 (c:ℕ) (e:List (ℕ × List (List ℕ))) (b:List _RC):Bool :=
 let l:=c-1;let d:=if c==1 then 2 else 1
 decide (b.length=24) &&
 (List.range 12).all (fun g =>
  match b[l*12+g]? with
  | none=>false
  | some sp =>
   let f:=if c==1 then sp.h/3 else (sp.h-4)/3
   _g6 c (sp.h:ℤ) &&
   decide ((sp.f84+sp.f85+f)%12=g) &&
   (decide (f=0)||e.any (fun p=>p.1==f))) &&
 (List.range (74-d)).all (fun o =>
  let n:=d+o
  e.any (fun p=>p.1==n) ||
  match b[l*12+n%12]? with
  | none=>false
  | some sp =>
   let f:=if c==1 then sp.h/3 else (sp.h-4)/3
   decide (sp.f84+sp.f85+f<=n))
lemma _b4 {c:ℕ} {b:List (ℕ × List (List ℕ))}
   (g:_a c b=true) {n:ℕ} (e:b.any (fun p=>p.1==n)=true) :
   _CG (if c=1 then List.replicate n 3 else 4::List.replicate n 3):=by
 rcases List.any_eq_true.mp e with ⟨⟨m,r⟩,d,f⟩;have t:m=n:=_BE.mp f;subst t;have q:=_AL.mp g (m,r) d;simp only[_A,_BE] at q;have s:=_v _ r q.1 q.2
 by_cases l:c=1
 . subst l;simpa using s
 . have o:(c==1)=false:=beq_false_of_ne l;simpa[l,o] using s
lemma _a6
   (h4:_CG [4])
   {c:ℕ} (hc:c=1∨c=2)
   {v5:List (ℕ × List (List ℕ))} (v3:_a c v5=true)
   {d:List _RC} (w2:d.all _b=true)
   (l:_n d=true)
   (v2:_c4 c v5 d=true)
   {n:ℕ} (hn:(if c=1 then 2 else 1)<=n) :
   _CG (if c=1 then List.replicate n 3 else 4::List.replicate n 3):=by
 simp only[_c4,_A,_D,_AL] at v2;rcases v2 with ⟨⟨hlen,v1⟩,s⟩
 have u:∀ e:_RC,_b e=true ->
     let y:=if c==1 then e.h/3 else (e.h-4)/3
     _g6 c (e.h:ℤ)=true ->
     (y=0∨v5.any (fun p=>p.1==y)=true) ->
     (e.f84+e.f85+y)%12=n%12 ->
     e.step=6->e.f84+e.f85+y<=n ->
     _CG (if c=1 then List.replicate n 3 else 4::List.replicate n 3):=by
   intro e w1 y w g v r hle;let f:=if c=1 then List.replicate y 3 else 4::List.replicate y 3
   have hG:_CG f:=by
     rcases g with h0 | v8
     . rcases hc with rfl | rfl
       . simp[f,h0];exact _f7
       . simp[f,h0];exact h4
     . exact _b4 v3 v8
   have v6:f.sum=e.h:=by
     rcases hc with rfl | rfl
     . simp only[_g6,_BS,↓reduceIte,_O,_A,_D] at w;simp only[f,y,_BS,↓reduceIte,_SR,smul_eq_mul];omega
     . simp only[_g6,show (2==1)=false by decide,_F,↓reduceIte,_A,_D] at w;simp only[f,y,show (2:ℕ)≠1 by decide,show (2==1)=false by decide,_F,↓reduceIte,List.sum_cons,_SR,smul_eq_mul];omega
   let k:=(n-(e.f84+e.f85+y))/12;rcases _e6 e w1 v6 k with ⟨B⟩;have t:=B.toGDL hG;have v0:y+(e.f84+e.step*k+(e.f85+e.step*k))=n:=(by rw[r];omega);rcases hc with rfl | rfl
   . simp only[f,↓reduceIte,<- List.replicate_add] at t ⊢;rwa[v0] at t
   . simp only[f,show (2:ℕ)≠1 by decide,↓reduceIte,List.cons_append,<- List.replicate_add] at t ⊢;rwa[v0] at t
 let ci:=c-1;have v9:ci < 2:=(by omega);have z:n%12 < 12:=Nat.mod_lt _ (by omega);have b:ci*12+n%12 < d.length:=(by omega);have o:=v1 (n%12) (_MR.mpr z);rw[List.getElem?_eq_getElem b] at o;simp only[_A,_O,_D] at o;rcases o with ⟨⟨w,v⟩,g⟩;set e:=d[ci*12+n%12]'b;have q:=_AL.mp w2 e (_GM b)
 by_cases h74:74<=n
 . simp only[_n,_A,_D,_AL] at l;have hu:=l.2 ci (_MR.mpr v9) (n%12) (_MR.mpr z);rw[show ci+1=c by omega,List.getElem?_eq_getElem b] at hu;simp only[_A,_D] at hu;have r:e.step=6:=hu.1.1.1.1.1.2;have hle74:e.f84+e.f85+(if c==1 then e.h/3 else (e.h-4)/3)<=74:=hu.1.1.1.1.2;exact u e q w g v r (by omega)
 . have hmin_eq:(if c==1 then 2 else 1)=(if c=1 then 2 else 1):=(by rcases hc with rfl | rfl<;>rfl);have w0:n-(if c==1 then 2 else 1) < 74-(if c==1 then 2 else 1):=(by omega);have v7:=s (n-(if c==1 then 2 else 1)) (_MR.mpr w0);have v4:(if c==1 then 2 else 1)+(n-(if c==1 then 2 else 1))=n:=(by omega);rw[v4] at v7;simp only[_O] at v7;rcases v7 with v8 | x
   . exact _b4 v3 v8
   . rw[List.getElem?_eq_getElem b] at x;simp only[_D] at x
     have r:e.step=6:=by
       simp only[_n,_A,_D,_AL] at l;have hu:=l.2 ci (_MR.mpr v9) (n%12) (_MR.mpr z);rw[show ci+1=c by omega,List.getElem?_eq_getElem b] at hu;simp only[_A,_D] at hu;exact hu.1.1.1.1.1.2
     exact u e q w g v r x
def _g7 {α:Type} (bits:ℕ) (dec:ℕ->α):ℕ->ℕ->List α
 | 0,_=>[]
 | n+1,w=>dec (w%(1<<<bits))::_g7 bits dec n (w >>> bits)
def _j7 (d:List ℕ) (b:ℕ):ℕ->ℕ->List ℕ
 | 0,_=>[]
 | fuel+1,cur =>
  let nxt:=d.getD cur 0
  if nxt==b then [cur] else cur::_j7 d b fuel nxt
def _e9 (d:List ℕ) (M:ℕ):ℕ->ℕ->List (List ℕ)
 | 0,_=>[]
 | n+1,vis =>
  let i:=M-1 - n
  if vis.testBit i then _e9 d M n vis
  else
   let b:=_j7 d i M i;let vis':=b.foldl (fun e x=>e|||(1<<<x)) vis
   b::_e9 d M n vis'
def _m2 (b:List ℕ):ℕ->ℕ->List ℕ × ℕ
 | 0,w=>([],w)
 | n+1,w =>
  let len:=b.length;let d:=w%len;let (rest,w'):=_m2 (b.eraseIdx d) n (w/len)
  (b.getD d 0::rest,w')
def _i9 (c n w:ℕ):(ℕ × List (List ℕ)) × ℕ :=
 let M:=(if c==1 then 0 else 4)+3*n;let (pi,w'):=_m2 (List.range M) M w;let b:=_e9 pi M M 0;let e:=b.filter (fun d=>d.length==4);let f:=b.filter (fun d=>d.length != 4)
 ((n,e++f),w')
def toF4':ℕ->Fin 4 | 0=>⟨0,by decide⟩ | 1=>⟨1,by decide⟩ | 2=>⟨2,by decide⟩ | _=>⟨3,by decide⟩
def _r (n w:ℕ):List _RC :=
 _g7 29 (fun v =>
  let d:=v%256;let v:=v >>> 8;let b:=v%256;let v:=v >>> 8;let h:=v%32;let v:=v >>> 5;let hs:=v%8;let v:=v >>> 3;let s1:=v%4;let v:=v >>> 2;let s2:=v%4
  { f84:=d,f85:=b,h:=h,hs:=hs,s1:=toF4' s1,s2:=toF4' s2,step:=if (v >>> 2)%2==1 then 6 else 0 }) n w
def _s9 (c n w:ℕ):List (List ℕ):=(_i9 c n w).1.2
def uN1 (n w:ℕ):=_s9 1 n w
def uN2 (n w:ℕ):=_s9 2 n w
lemma _h {α:Type} {p:α->Bool} {a b:List α}
  (d:a.all p=true) (e:b.all p=true):(a++b).all p=true:=by
 simp[d,e]
def _i1 (c:ℕ):List (ℕ × ℕ) :=
 if c==1 then [(48,22),(25,5),(74,36),(51,11),(40,22),(29,9),(42,16),(43,11),(68,30),(33,5),(46,16),(35,7)] else [(48,14),(25,5),(38,6),(27,5),(28,6),(41,7),(54,8),(31,5),(32,6),(33,5),(34,6),(47,7)]
def _a7 (b:List _RC):Bool :=
 decide (b.length=24) &&
 (List.range 2).all fun g =>
  let c:=g+1
  (List.range 12).all fun d =>
   match b[g*12+d]? with
   | none=>false
   | some sp =>
    let p:=(_i1 c).getD d (74,36);let l:=if c==1 then sp.h/3 else (sp.h-4)/3;let f:=sp.f84+sp.f85+l;let e:=if sp.hs<=1 then sp.h else 0
    _g6 c (sp.h:ℤ) &&
    decide (sp.step=6) &&
    decide (f=p.1) &&
    decide (f%12=d) &&
    decide (8<=sp.f84+e) &&
    decide (f+4<=2*sp.f84+p.2) &&
    decide (f+2*e<=2*sp.f85+p.2)
lemma _d7
  (h4:_CG [4])
  (v9:∀ n,2<=n->_CG (List.replicate n 3))
  (v7:∀ n,1<=n->_CG (4::List.replicate n 3))
  {d:List _RC} (w1:d.all _b=true)
  (v0:_a7 d=true)
  {c u:ℕ} (hc:c=1∨c=2) {b:List ℕ} (v3:∀ L ∈ b,5<=L∧L%2=1)
  (g:let p:=(_i1 c).getD ((u+b.length)%12) (74,36);p.1<=u+b.length∧b.length+p.2<=u) :
  _C0 c u b:=by
 simp only[_a7,_A,_D,_AL] at v0;rcases v0 with ⟨hlen,z⟩;let ci:=c-1;have w0:ci < 2:=(by omega);have v4:ci+1=c:=(by omega);let o:=(u+b.length)%12;have v2:o < 12:=Nat.mod_lt _ (by omega);have l:ci*12+o < d.length:=(by omega);have f:=z ci (_MR.mpr w0) o (_MR.mpr v2);rw[v4,List.getElem?_eq_getElem l] at f;dsimp only at f g;change ((_i1 c).getD o (74,36)).1<=u+b.length∧b.length+((_i1 c).getD o (74,36)).2<=u at g;simp only[_A,_D] at f;rcases f with ⟨⟨⟨⟨⟨⟨v8,e⟩,t⟩,s⟩,x⟩,y⟩,w⟩;set q:=d[ci*12+o]'l;have v1:=_AL.mp w1 q (_GM l);let sh:=if c==1 then q.h/3 else (q.h-4)/3;let n0:=q.f84+q.f85+sh;let k:=(u+b.length-n0)/12
 have v:sh=(if c=1 then q.h/3 else (q.h-4)/3):=by
  rcases hc with rfl | rfl<;>simp[sh]
 have hk12:n0+12*k=u+b.length:=by
  have h1:=g.1;dsimp only[n0,k,sh,o] at t s h1 ⊢;omega
 have h1m:n0+4<=2*q.f84+((_i1 c).getD o (74,36)).2:=y
 have r:(if q.hs<=1 then q.f84+6*k+q.h else q.f84+6*k)+b.length <=
   (q.f84+6*k)+(q.f85+6*k):=by
  have v5:n0+2*(if q.hs<=1 then q.h else 0)<=2*q.f85+((_i1 c).getD o (74,36)).2:=w;have h2:=g.2
  by_cases v6:q.hs<=1<;>simp only[v6,↓reduceIte] at v5 ⊢<;>omega
 refine _k7 h4 v9 v7 q v1 hc v3 v8 k (by rw[e,<- v];omega)
  (by rw[e];split_ifs at x ⊢<;>omega) (by rw[e];have h2:=g.2;omega) (by rw[e];exact r)
lemma _l0:_CG [4]:=_v [4] [[0,2,3,1]] (by decide) (by decide)
def regC24_0:=_r 2 0x29001a191291617
def regC24_1:=_r 2 0x29003a2d12f2223
def regC24_2:=_r 2 0x290022191291213
def regC24_3:=_r 2 0x290032251291611
def regC24_4:=_r 2 0x2900222112f221d
def regC24_5:=_r 2 0x290026211291813
def regC24_6:=_r 2 0x22881a1914d111c
def regC24_7:=_r 2 0x228816211471312
def regC24_8:=_r 2 0x2294222d1470b10
def regC24_9:=_r 2 0x22881a2514d171c
def regC24_10:=_r 2 0x228822211470d12
def regC24_11:=_r 2 0x22942e2d1471110
def regC24Specs:List _RC:=regC24_0++regC24_1++regC24_2++regC24_3++regC24_4++regC24_5++regC24_6++regC24_7++regC24_8++regC24_9++regC24_10++regC24_11
def _o8:=[(2,uN1 2 0x67),(3,uN1 3 0x528e6),(4,uN1 4 0x3feef63),(5,uN1 5 0x7e89f558ae)]
def _q4:=[(6,uN1 6 0x1225e962e54208),(7,uN1 7 0x16c9de8478ae6ad8e),(8,uN1 8 0x490a6ee9d89ddab81e52),(9,uN1 9 0x232d334cec05b3f4fef29ac7)]
def _p9:=[(10,uN1 10 0xd13e040706c476514eafcf895a1),(11,uN1 11 0x56cfbfa5575410fa537a0b571e0bef2),(12,uN1 12 0x445309886e6664039981a63df59f861f061),(13,uN1 13 0x392ab8ba810c2bc839696e214e49e35e902d6f5)]
def _o2:=[(14,uN1 14 0x3c1580ba8647485c463b47fb98113861c725630e78f),(15,uN1 15 0x4e0ea0ad8059bbaf52f7ea5441e1a9afd59e265f7862ab3),(16,uN1 16 0x7b9a69defc2166b5086acdbc089b1f768e098848fcd259ee7f1),(17,uN1 17 0xeba8f8b98ad088cd3a349fe517b6a5e7523d90144475251c4bfef93)]
def _p1:=[(18,uN1 18 0x217277f64d211358817317578f108d3ecaafd0dd169d88c77b28267c0be5),(19,uN1 19 0x59996c6eb6d4398d5d17f0aa50bdef5e9c6f402df5973dd4ac9d4c0077017973)]
def _m7:=[(20,uN1 20 0x118b5727ef29e8174841a0bcfa6fb3d1fe4cbb65a62125a1ed4c4a1d901bc734e6a9f),(21,uN1 21 0x3fc8f1dc3c9e259131b0f0b6352a3331dad8356b88a9ab311a0d44e1ac7c7a9ed575aee7d)]
def _o9:=[(22,uN1 22 0x10b395943e5fa40e6ba77f44a0279b52e567685f0568863fd9c54c262d046d5250910ca3d1e8b1),(23,uN1 23 0x501d2eb4c4a232120a1273fb292df93c45d91e88b60f8ac65deeae410d11394bc1d3a91ec2b7f88e63)]
def _n8:=[(24,uN1 24 0x1b5705796694440f95b9fb44b2886f27c624502bb82f97de061034aa2237a15f0dbf2b3d689de35aac1af39),(26,uN1 26 0x49934972874022a578a4b81452bf2005a41b1960f71d2cd47dc85e7869add7e3ab7d49451cdff9086a9d2a2e1a6fcadb)]
def _m6:=[(27,uN1 27 0xa472132f2bd8408352e2546b72e608f4fa6e8ba29db5c4deca2b2a6436daebc4066240a792ee8c76a8570981694fb3f28bb0),(28,uN1 28 0x13958df4743d859ee98d847b75642fc1ca35eb1a3e6fdd3c53f30702da33ef939c10dfbb0f8b9f7c739da0e06eaf769a71e931859c)]
def _o4:=[(30,uN1 30 0x7fc144aa2685478f182faeb5dc272e014eb498e76ec5e0af295727a6a56914d81d965b3f125c7be09f132fcf533eaf955f9a1143cb9bfec818f),(31,uN1 31 0x1b41ab5b4f02e588621822efd792a17fabd3d04056638bbe83521430ff9c6acff4db7c517ded7ef85b92ee83998d5542a8d042b3fc666302130359d2)]
def _k0:=[(32,uN1 32 0x11761fb7c64b061de7188e4a9907dde70c8351f4d3fb74b35d82bb6c416430712ec637b6729b80794238b8a6ffcf4704e724e48a55158aae9c4cc80ff5464),(34,uN1 34 0x4462d40b5a2c8b0f1c0de26ac03e8c4061bbab0f514f455d31f94a4776e9dfd2136f432c24bcfa1267980f3bf9798e37121b1e6b15bec41527d9e700504c37c7e2dfa63)]
def _k9:=[(36,uN1 36 0x55b12f7bc10c533589468e4abdf2cffb2753b7917cc8c80678360a837c640267e5257cfca1d3a8aa70eab4716dea0a96c471102df7906654980feea5da7b527e56fee09cf4282114a),(38,uN1 38 0x95a71835276a3e603b2e3fee983e93dd4ffd8794f9ffc0e358477cc17877515102f129851cd570c67749fcb035178ff586cb72f1699a2a1d1b16e93eda0160f98a942be1362adf3d11802f88337)]
def _k1:=[(39,uN1 39 0x316449307b31bae099b1952a618c82653884f45ecc8109a934160319e000eb4c3b685e3ab526e28a964524c0333089d97bf8b660d2046d1c379791c4194d42a317e80b8840432b9edc715a228df04339)]
def _k6:=[(44,uN1 44 0x1355bb04be109de4326575ed27c75c15a524891f0144d8b564bdf6748571b23153c2a39131331281258a39b15557be72abdc220981251440f88f4eb68f98ed3c7bf4bba2e9beff7bb860826b7b0f70639144a66a67a8a3f862830acefdd)]
def _j9:=[(50,uN1 50 0x1d07da7ecb62cbddc2a166afb4cb7e402db5f32a6735a71fbdef62a8877697397f08d28515d98de29683b6af785ba3f9ce57a4ed325dd380f4975c917779b6b2608e588c33786aa04373971bf45262c6d53c0d2f29d1f8e4c38c133a089134e134fc3b76e33ddb3d69fe35ec9eb)]
def _l4:=[(56,uN1 56 0x17932fa79d3a42e8ec378d7be336a6db71f89745d530ac65ddbb380237b46ec66964b7952902147fd2e23475cfa0f57ccc6a1b25c4fae49adfa3b63cbaecc48aedcf222e805750c59d07820c95315aefb434d82293b310c67dec6243ee0c87bb9410982f39037efa0c7387414015ec76e914d43931f3b10a8b088bc77819)]
def _k5:=[(62,uN1 62 0x83700bbaa0017902770e4bd2ff7bb23a9882cd48db517d3fce6c27dcbe23041f37bcc59b46f260eadaef3af01b35c8f65747d795ac5e2e96257cb59f6e54854ff437fcf51bafc56093abe36ae816985c169efbc88ebb346aec5a8c929a0147b5650384532d6e58c9a90664a7af168dec06b4c3254dd991e2dba3b600045cf9e6dab298454de38cea89ee91e57354f)]
def _h7:=_o8++_q4++_p9++_o2++_p1++_m7++_o9++_n8++_m6++_o4++_k0++_k9++_k1++_k6++_j9++_l4++_k5
def _p6:=[(1,uN2 1 0xb77),(2,uN2 2 0x20faa1),(3,uN2 3 0x16096c391),(4,uN2 4 0xf801204d92c)]
def _o0:=[(5,uN2 5 0xad7028d01da62e),(6,uN2 6 0x37d84cf8d063172b39),(7,uN2 7 0x5d46068f9669ea33be13d),(8,uN2 8 0x2fc98db66fe4063f92f8f7ddf)]
def _n4:=[(9,uN2 9 0x13a7ce4017e21991e79a44f7481ef),(10,uN2 10 0xb492e964aded107d5d315743eaafb19a),(11,uN2 11 0x744416a022de03aadca4c42e6e9597b2e322),(12,uN2 12 0x8eeacaf8f4b043371eb6d1c0dd646fb15c4856c0)]
def _o6:=[(13,uN2 13 0x5667666b76a8e6b7f4d58b00e852f920871c0ac560d6),(14,uN2 14 0xe06a0e4a69b8612e39f15f35d851b34928a803e11e8b7fcd),(15,uN2 15 0x17a88e3a72468fc8c236dc1a5a6dc0b3876975bfa0d9a26d4b697),(16,uN2 16 0x2fde5283fe1aaa943cabd95e81da0fa31cb3ec8fd99cd60ebdfa6772e)]
def _n7:=[(17,uN2 17 0x72f97c317e9e549ac3c08b45b0524c3bfa1c05637ddc58ce10c120a73a7d4),(18,uN2 18 0x144cc2911469db81a92249612ccf73d8891ac459fba533ce4dc9b1f23889b01b8a),(19,uN2 19 0x281369361461474f0bcfa75e4858cea13e75286241f2ef16d1538be872d84987f49d7)]
def _n2:=[(20,uN2 20 0xff23c771a33be9297c7a2429d55dfc52153e63261ac3fb4d9d8f57f9f06266a2e7ec23abb2),(21,uN2 21 0x45f0025cbe060f71bca8305d5ee63fbe99133ab42d91102a62db00646940854e0dc9c0d61f8239e)]
def _o1:=[(22,uN2 22 0x15e7fac56b9726f36c7f49eaed7d99d322f043e4eb194fcfb5002ee4e74cb8617d0d38b4556d9eb4f228),(23,uN2 23 0x7cbd08f9e40aac117146bf30d3a892bd45c694f71c9997ab82fb3d71b08d25b8fd304edab7ca0d3a08bfaf2b)]
def _q3:=[(24,uN2 24 0x322d608cd9620ad5d3c7f05758d9d9babd6ad5e9246fcb020203cced1e54e4e6da19faed5f59341b4bcbfa4028b9b),(26,uN2 26 0xb816d64dff9e0c5776e41e6def10e90946d68cd203138509dc44b0b4d21df4a2f701129f6014d97368736711c92eb824899c99)]
def _n0:=[(29,uN2 29 0x2d69b3687bb15e6f650e4bf536ea8a7f989f8552815ec14bf772b7223d6d1621485f31008b33e29d92de1c3446d53e826072948c23c60fd2c57d1),(30,uN2 30 0x22d4fb39eb2388092754d8932ae1da4c5d4f4cc7074be25350c523f7fbc0d0d75c988463db3d9b7a4835d80bfb74f9a3c71610b4d8ef0eea89ee3f5963)]
def _q1:=[(35,uN2 35 0x247c7137b1323f6dcb72c62015c90a4669ff8f081016f0df6c4b8c3af42c17c4f894bf77b32b51c8bf181c2afe81dcfdfbd851648205fa457724b27b18d61b1723a51261c6649096306),(36,uN2 36 0x2f95832f9fca0614d2db1288113abec817f0e4297c7788db285dacfcd2883fae583115fbcbac4b8206e29af342b2f00fbf798f0624cadf5818cc4865b15f80e832aec2f4b0e99c437c355c52)]
def _l5:=[(42,uN2 42 0x494748bb19c4de7c46609396cbd0f588478c048403224bf626a7af8064bfd93b2a144adb48d04f716909eda1cc7d0188b031ab92d8b8dbeb70a3889b750a39b2a123a4468b769268ac65e43638ff1ec71e6664d026625b07c8c38f0)]
def _i0:=_p6++_o0++_n4++_o6++_n7++_n2++_o1++_q3++_n0++_q1++_l5
def regC24_0_d:PLift (regC24_0.all _b=true):=⟨by decide +kernel⟩
def regC24_1_d:PLift (regC24_1.all _b=true):=⟨by decide +kernel⟩
def regC24_2_d:PLift (regC24_2.all _b=true):=⟨by decide +kernel⟩
def regC24_3_d:PLift (regC24_3.all _b=true):=⟨by decide +kernel⟩
def regC24_4_d:PLift (regC24_4.all _b=true):=⟨by decide +kernel⟩
def regC24_5_d:PLift (regC24_5.all _b=true):=⟨by decide +kernel⟩
def regC24_6_d:PLift (regC24_6.all _b=true):=⟨by decide +kernel⟩
def regC24_7_d:PLift (regC24_7.all _b=true):=⟨by decide +kernel⟩
def regC24_8_d:PLift (regC24_8.all _b=true):=⟨by decide +kernel⟩
def regC24_9_d:PLift (regC24_9.all _b=true):=⟨by decide +kernel⟩
def regC24_10_d:PLift (regC24_10.all _b=true):=⟨by decide +kernel⟩
def regC24_11_d:PLift (regC24_11.all _b=true):=⟨by decide +kernel⟩
def nc3_1_0_d:PLift (_a 1 _o8=true):=⟨by decide +kernel⟩
def nc3_1_1_d:PLift (_a 1 _q4=true):=⟨by decide +kernel⟩
def nc3_1_2_d:PLift (_a 1 _p9=true):=⟨by decide +kernel⟩
def nc3_1_3_d:PLift (_a 1 _o2=true):=⟨by decide +kernel⟩
def nc3_1_4_d:PLift (_a 1 _p1=true):=⟨by decide +kernel⟩
def nc3_1_5_d:PLift (_a 1 _m7=true):=⟨by decide +kernel⟩
def nc3_1_6_d:PLift (_a 1 _o9=true):=⟨by decide +kernel⟩
def nc3_1_7_d:PLift (_a 1 _n8=true):=⟨by decide +kernel⟩
def nc3_1_8_d:PLift (_a 1 _m6=true):=⟨by decide +kernel⟩
def nc3_1_9_d:PLift (_a 1 _o4=true):=⟨by decide +kernel⟩
def nc3_1_10_d:PLift (_a 1 _k0=true):=⟨by decide +kernel⟩
def nc3_1_11_d:PLift (_a 1 _k9=true):=⟨by decide +kernel⟩
def nc3_1_12_d:PLift (_a 1 _k1=true):=⟨by decide +kernel⟩
def nc3_1_13_d:PLift (_a 1 _k6=true):=⟨by decide +kernel⟩
def nc3_1_14_d:PLift (_a 1 _j9=true):=⟨by decide +kernel⟩
def nc3_1_15_d:PLift (_a 1 _l4=true):=⟨by decide +kernel⟩
def nc3_1_16_d:PLift (_a 1 _k5=true):=⟨by decide +kernel⟩
def nc3_2_0_d:PLift (_a 2 _p6=true):=⟨by decide +kernel⟩
def nc3_2_1_d:PLift (_a 2 _o0=true):=⟨by decide +kernel⟩
def nc3_2_2_d:PLift (_a 2 _n4=true):=⟨by decide +kernel⟩
def nc3_2_3_d:PLift (_a 2 _o6=true):=⟨by decide +kernel⟩
def nc3_2_4_d:PLift (_a 2 _n7=true):=⟨by decide +kernel⟩
def nc3_2_5_d:PLift (_a 2 _n2=true):=⟨by decide +kernel⟩
def nc3_2_6_d:PLift (_a 2 _o1=true):=⟨by decide +kernel⟩
def nc3_2_7_d:PLift (_a 2 _q3=true):=⟨by decide +kernel⟩
def nc3_2_8_d:PLift (_a 2 _n0=true):=⟨by decide +kernel⟩
def nc3_2_9_d:PLift (_a 2 _q1=true):=⟨by decide +kernel⟩
def nc3_2_10_d:PLift (_a 2 _l5=true):=⟨by decide +kernel⟩
def regC24Univ_d:PLift (_n regC24Specs=true):=⟨by decide +kernel⟩
def regC24Exact_d:PLift (_a7 regC24Specs=true):=⟨by decide +kernel⟩
def smallNC3_1_cov_d:PLift (_c4 1 _h7 regC24Specs=true):=⟨by decide +kernel⟩
def smallNC3_2_cov_d:PLift (_c4 2 _i0 regC24Specs=true):=⟨by decide +kernel⟩
lemma _o3:regC24_0.all _b=true:=regC24_0_d.down
lemma _n9:regC24_1.all _b=true:=regC24_1_d.down
lemma _n1:regC24_2.all _b=true:=regC24_2_d.down
lemma _n6:regC24_3.all _b=true:=regC24_3_d.down
lemma _p7:regC24_4.all _b=true:=regC24_4_d.down
lemma _q2:regC24_5.all _b=true:=regC24_5_d.down
lemma _m5:regC24_6.all _b=true:=regC24_6_d.down
lemma _m3:regC24_7.all _b=true:=regC24_7_d.down
lemma _q0:regC24_8.all _b=true:=regC24_8_d.down
lemma _p3:regC24_9.all _b=true:=regC24_9_d.down
lemma _l9:regC24_10.all _b=true:=regC24_10_d.down
lemma _m1:regC24_11.all _b=true:=regC24_11_d.down
lemma _c7:regC24Specs.all _b=true:=_h (_h (_h (_h (_h (_h (_h (_h (_h (_h (_h (_o3) (_n9)) (_n1)) (_n6)) (_p7)) (_q2)) (_m5)) (_m3)) (_q0)) (_p3)) (_l9)) (_m1)
lemma _s0:_a 1 _o8=true:=nc3_1_0_d.down
lemma _s8:_a 1 _q4=true:=nc3_1_1_d.down
lemma _r6:_a 1 _p9=true:=nc3_1_2_d.down
lemma _s5:_a 1 _o2=true:=nc3_1_3_d.down
lemma _s3:_a 1 _p1=true:=nc3_1_4_d.down
lemma _r2:_a 1 _m7=true:=nc3_1_5_d.down
lemma _q9:_a 1 _o9=true:=nc3_1_6_d.down
lemma _r4:_a 1 _n8=true:=nc3_1_7_d.down
lemma _s6:_a 1 _m6=true:=nc3_1_8_d.down
lemma _r8:_a 1 _o4=true:=nc3_1_9_d.down
lemma _m9:_a 1 _k0=true:=nc3_1_10_d.down
lemma _p4:_a 1 _k9=true:=nc3_1_11_d.down
lemma _p8:_a 1 _k1=true:=nc3_1_12_d.down
lemma _p0:_a 1 _k6=true:=nc3_1_13_d.down
lemma _o7:_a 1 _j9=true:=nc3_1_14_d.down
lemma _p5:_a 1 _l4=true:=nc3_1_15_d.down
lemma _m4:_a 1 _k5=true:=nc3_1_16_d.down
lemma _l1:_a 1 _h7=true:=_h (_h (_h (_h (_h (_h (_h (_h (_h (_h (_h (_h (_h (_h (_h (_h (_s0) (_s8)) (_r6)) (_s5)) (_s3)) (_r2)) (_q9)) (_r4)) (_s6)) (_r8)) (_m9)) (_p4)) (_p8)) (_p0)) (_o7)) (_p5)) (_m4)
lemma _r5:_a 2 _p6=true:=nc3_2_0_d.down
lemma _r7:_a 2 _o0=true:=nc3_2_1_d.down
lemma _s1:_a 2 _n4=true:=nc3_2_2_d.down
lemma _s4:_a 2 _o6=true:=nc3_2_3_d.down
lemma _q8:_a 2 _n7=true:=nc3_2_4_d.down
lemma _r3:_a 2 _n2=true:=nc3_2_5_d.down
lemma _r1:_a 2 _o1=true:=nc3_2_6_d.down
lemma _s7:_a 2 _q3=true:=nc3_2_7_d.down
lemma _q7:_a 2 _n0=true:=nc3_2_8_d.down
lemma _r0:_a 2 _q1=true:=nc3_2_9_d.down
lemma _n5:_a 2 _l5=true:=nc3_2_10_d.down
lemma _k2:_a 2 _i0=true:=_h (_h (_h (_h (_h (_h (_h (_h (_h (_h (_r5) (_r7)) (_s1)) (_s4)) (_q8)) (_r3)) (_r1)) (_s7)) (_q7)) (_r0)) (_n5)
lemma _h5:_n regC24Specs=true:=regC24Univ_d.down
lemma _g5:_a7 regC24Specs=true:=regC24Exact_d.down
lemma _i2:_c4 1 _h7 regC24Specs=true:=smallNC3_1_cov_d.down
lemma _h9:_c4 2 _i0 regC24Specs=true:=smallNC3_2_cov_d.down
lemma _d8 (n:ℕ) (b:2<=n):_CG (List.replicate n 3):=by
 simpa using _a6 _l0 (Or.inl rfl) _l1 _c7 _h5 _i2 (by simpa using b)
lemma _b7 (n:ℕ) (b:1<=n):_CG (4::List.replicate n 3):=by
 simpa using _a6 _l0 (Or.inr rfl) _k2 _c7 _h5 _h9 (by simpa using b)
theorem main_proof:OMA.R_arxiv_1908_11300_R2.H1:=by
 intro n l odd5 e d f;rw[<- _c1];rcases f with g | b
 . subst g
   cases n
   . simpa using _d8 l (by simp at d;omega)
   . simpa using _b7 l (by simp at d;omega)
 . cases n
   . simp only[_F,↓reduceIte] at b ⊢;simpa[_C0] using _d7 _l0 _d8 _b7 _c7 _g5 (c:=1) (Or.inl rfl) e b
   . simp only[↓reduceIte] at b ⊢;simpa[_C0] using _d7 _l0 _d8 _b7 _c7 _g5 (c:=2) (Or.inr rfl) e b
end HertzPicouleau

theorem OMA.solution : OMA.R_arxiv_1908_11300_R2.H1 := HertzPicouleau.main_proof
