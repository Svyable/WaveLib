// SPDX-License-Identifier: 0BSD
// Query values are plain text, never markup. Unknown filters are discarded.
export function readCatalogQuery(href,{families=[],statuses=[]}={}){
 const p=new URL(href).searchParams;
 const q=(p.get("q")||"").trim();
 const family=p.get("family")||"",status=p.get("status")||"";
 return {q,family:families.includes(family)?family:"",status:statuses.includes(status)?status:""};
}
export function catalogQueryURL(href,{q="",family="",status=""}={}){
 const url=new URL(href);
 for(const [key,value] of [["q",q.trim()],["family",family],["status",status]]){
  if(value)url.searchParams.set(key,value);else url.searchParams.delete(key);
 }
 return url;
}
