// Expiry slot of a browser payment (V2-PIN-6, client R12).
// The Pool accepts a payment while its clock slot is at most the statement's `expiry_slot`, a u32 field.
// The slot is the confirmed slot read when the payment is built plus a window. The default is 900
// slots, about six minutes: on public devnet 320 to 440 slots passed between setting the expiry and
// the payment landing. The slot of the last balance scan is not used: a scan reads finalized state,
// which is at least about 32 slots behind the confirmed slot, and a payment step often runs in a
// worker call that made no scan at all (or a long time after the last one).
export const DEFAULT_EXPIRY_WINDOW_SLOTS=900;
export const EXPIRY_SLOT_MAX=4294967295;

export function expiryWindow(value){
 if(value===undefined||value===null)return DEFAULT_EXPIRY_WINDOW_SLOTS;
 const w=typeof value==='number'?value:NaN;
 if(!Number.isSafeInteger(w)||w<1||w>EXPIRY_SLOT_MAX)throw Error('expiry window must be a whole number of slots from 1 to 4294967295');
 return w;
}

// currentSlot() returns the confirmed slot; it is called exactly once. Saturates at u32::MAX.
export function expirySlot({currentSlot,windowSlots}){
 const w=expiryWindow(windowSlots);
 const raw=currentSlot();
 const now=(typeof raw==='number'||(typeof raw==='string'&&raw!==''))?Number(raw):NaN;
 if(!Number.isSafeInteger(now)||now<0)throw Error('current slot unavailable; no payment was built');
 return {expiry_slot:Math.min(EXPIRY_SLOT_MAX,now+w),read_slot:now,window:w};
}
